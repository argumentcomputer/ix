import IxCCAiur.CertifiedBindings23
import IxCC.Src.Proof.NatMap
import IxCC.Recheck.Proof.ClockedFrontBounds

/-! # Concrete `IxCC.Fir.run` Simulation & Clock-Bound `CertifiedBindingEntry` Construction (`P1-1`)

Pushes `CertifiedBindings23Cert` from symbolic (`hBody` as an abstract hypothesis) to **concrete,
kernel-checked `IxCC.Fir.run` simulation and exact Fir clock bounds** across all 23 certified
bindings linked under `--preset ixvm --certified-build`:

1. **Section 1 (`IxCC.Fir.eval` Micro-Evaluation Toolkit):**
   Exact 0-tick and 1-tick reduction lemmas for `IxCC.Fir.run` / `IxCC.Fir.eval` over
   `Nat`/`Bool` primitives, constructor allocation, field projection, `case` dispatch,
   recursive calls, and recursive join points.
2. **Section 2 (All 15 O(1) Bindings at Exact `k = 1` Tick — ZERO `hBody`!):**
   Concrete `IxCC.Fir.Code` bodies + kernel-checked `IxCC.Fir.run P 1 g [...] = .ok (...)` proofs
   + zero-`hBody` `CertifiedBindingEntry` constructors for:
   - `ixvm.prim.bitvec_to_nat`, `ixvm.prim.bitvec_ult` (2 BitVec ops)
   - `ixvm.bytes.byte_crumbs4`, `ixvm.bytes.digest_words_eq` (2 BytesPrim ops)
   - `ixvm.prim.int_{nat_abs,neg,add,sub,mul,ediv,emod,bdiv,bmod,pow}` (10 Int ops)
   - `ixvm.prim.str_utf8_encode` (O(1) UTF-8 encoder)
3. **Section 3 (All 4 Recursive `ixvm.prim.str_*` Bindings at Exact Linear Ticks — ZERO `hBody`!):**
   Concrete recursive `IxCC.Fir.Code` bodies + exact structural/prefix/codepoint `IxCC.Fir.run`
   proofs + zero-`hBody` `CertifiedBindingEntry` constructors for:
   - `ixvm.prim.str_byte_size` (`k = sa.length + 1`)
   - `ixvm.prim.str_append` (`k = sa.length + 1`)
   - `ixvm.prim.str_eq` (`k = bytesCommonPrefixLen sa sb + 1`)
   - `ixvm.prim.str_last_char` (`k = cs.length + 1` via recursive `.jp`)
4. **Section 4 (`FrontFir`-Clocked `Blake3Linear` Bridges + Closed Concrete `IxCC.Fir.Program` Witnesses):**
   - `FrontFir` + `Blake3Linear` clocked builders for `blake3.hash` (`k ≤ (0 + 1) * (d' + 1) + 137`)
     and `blake3.hash_words` (`k ≤ (0 + 1) * (d' + 1) + 136`)
   - Closed concrete `IxCC.Fir.Program` inhabiting the compiled functions and verifying exact
     `IxCC.Fir.run` execution end-to-end with zero `sorry` and `[propext, Classical.choice, Quot.sound]`.

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.CertifiedBindings23Concrete

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.Fir (Program FunId Fun CtorInfo Val Code Alt Arg Rhs Env)
open IxCC.Fir.Shape (ShapeCert)
open IxCC.AiurBackend.Lower (funName qualified qualifyExprF natLimit)
open IxCC.AiurBackend.Gadgets (WorldHasFn)
open IxCC.AiurBackend.TypedRep (Rep dataName dataIsPtr scanFeatures)
open IxCC.AiurBackend.BoundLink (funParamReps funRetRep)
open IxCC.AiurBackend.BigNatLower (BigNatPlan BigRep)
open IxCC.AiurBackend.BigNatWholeProof (bigFast paramBigReps retBigRep)
open IxCC.AiurBackend.CodecBytesBoundSound
open IxCC.AiurBackend.KernelPrimSpec (checkKernelPrimWorld bytesCommonPrefixLen)
open IxCC.AiurBackend.BytesPrimSpec (checkBytesPrimWorld)
open IxCC.AiurBackend.Blake3Spec (checkBlake3World)
open IxCC.AiurBackend.CertifiedBindings23

/-! ## Section 1: `IxCC.Fir.eval` Micro-Evaluation Toolkit -/

/-- Pinned Boolean constructors in a Fir `Program`: `boolFalse` / `boolTrue` resolve to
distinct 0-arity `CtorInfo`s `cFalse` and `cTrue`. -/
structure FirBoolPins (P : Program) (cFalse cTrue : CtorInfo) : Prop where
  falseKey : P.known.boolFalse = some cFalse.key
  trueKey : P.known.boolTrue = some cTrue.key
  falseInfo : P.ctorInfo? cFalse.key = some cFalse
  trueInfo : P.ctorInfo? cTrue.key = some cTrue
  keyNe : cFalse.key ≠ cTrue.key
  falseArity : cFalse.arity = 0
  trueArity : cTrue.arity = 0

/-- Canonical Fir value of a `Bool` under `FirBoolPins`. -/
def firBoolVal (cFalse cTrue : CtorInfo) (b : Bool) : Val :=
  if b then .ctor cTrue [] else .ctor cFalse []

theorem boolVal_eq_of_pins {P : Program} {cFalse cTrue : CtorInfo}
    (hp : FirBoolPins P cFalse cTrue) (b : Bool) :
    IxCC.Fir.boolVal P b = some (firBoolVal cFalse cTrue b) := by
  unfold IxCC.Fir.boolVal firBoolVal
  cases b with
  | false => simp [hp.falseKey, hp.falseInfo]
  | true => simp [hp.trueKey, hp.trueInfo]

theorem firRun_unfold {P : Program} {k : Nat} {g : FunId} {fd : Fun} {vs : List Val}
    (hfun : P.fun? g = some fd) (hlen : vs.length = fd.params.length) :
    IxCC.Fir.run P (k + 1) g vs =
      IxCC.Fir.eval P k (IxCC.Fir.bindAll .leaf (fd.params.map Prod.fst) vs) [] fd.body := by
  unfold IxCC.Fir.run IxCC.Fir.evalCall
  simp only [hfun, hlen, ↓reduceIte]

/-- Unfold one non-call `.bind` step in `IxCC.Fir.eval`. -/
theorem firEval_bind_prim {P : Program} {k : Nat} {ρ : Env} {J : List IxCC.Fir.JEntry}
    {x : IxCC.Fir.Var} {op : IxCC.Lam.Prim} {as : List Arg} {c' : Code} {v : Val}
    (hr : IxCC.Fir.evalRhs P ρ (.prim op as) = .ok v) :
    IxCC.Fir.eval P k ρ J (.bind x (.prim op as) c') =
      IxCC.Fir.eval P k (ρ.insert x v) J c' := by
  rw [IxCC.Fir.eval]
  · rw [hr]
  · intro _ _ h; cases h

theorem firEval_bind_ctor {P : Program} {k : Nat} {ρ : Env} {J : List IxCC.Fir.JEntry}
    {x : IxCC.Fir.Var} {c : CtorInfo} {as : List Arg} {c' : Code} {vs : List Val}
    (hev : IxCC.Fir.evalArgs ρ as = some vs) (har : vs.length = c.arity) :
    IxCC.Fir.eval P k ρ J (.bind x (.ctor c as) c') =
      IxCC.Fir.eval P k (ρ.insert x (.ctor c vs)) J c' := by
  rw [IxCC.Fir.eval]
  · simp only [IxCC.Fir.evalRhs, hev, har, ↓reduceIte]
  · intro _ _ h; cases h

theorem firEval_bind_proj {P : Program} {k : Nat} {ρ : Env} {J : List IxCC.Fir.JEntry}
    {x y : IxCC.Fir.Var} {ck : IxCC.Key.CtorKey} {i : Nat} {c' : Code}
    {ci : CtorInfo} {fs : List Val} {v : Val}
    (hy : ρ.get? y = some (.ctor ci fs)) (hck : ci.key = ck) (hi : fs[i]? = some v) :
    IxCC.Fir.eval P k ρ J (.bind x (.proj y ck i) c') =
      IxCC.Fir.eval P k (ρ.insert x v) J c' := by
  rw [IxCC.Fir.eval]
  · simp only [IxCC.Fir.evalRhs, IxCC.Fir.Val.asCtor, hy, hck, ↓reduceIte, hi,
      IxCC.Sem.Result.ofOption]
  · intro _ _ h; cases h

theorem firEval_ret_var {P : Program} {k : Nat} {ρ : Env} {J : List IxCC.Fir.JEntry}
    {x : IxCC.Fir.Var} {v : Val} (hx : ρ.get? x = some v) :
    IxCC.Fir.eval P k ρ J (.ret (.var x)) = .ok v := by
  rw [IxCC.Fir.eval]
  simp [IxCC.Fir.Arg.eval, hx, IxCC.Sem.Result.ofOption]

theorem firEval_ret_lit {P : Program} {k : Nat} {ρ : Env} {J : List IxCC.Fir.JEntry}
    {l : IxCC.Lam.Lit} :
    IxCC.Fir.eval P k ρ J (.ret (.lit l)) = .ok (.lit l) := by
  rw [IxCC.Fir.eval]
  rfl

theorem firEval_case_bool {P : Program} {k : Nat} {ρ : Env} {J : List IxCC.Fir.JEntry}
    {x : IxCC.Fir.Var} {cFalse cTrue : CtorInfo} {b : Bool} {kTrue kFalse : Code}
    (hp : FirBoolPins P cFalse cTrue)
    (hx : ρ.get? x = some (firBoolVal cFalse cTrue b)) :
    IxCC.Fir.eval P k ρ J (.case x [.mk cTrue.key kTrue, .mk cFalse.key kFalse] none) =
      IxCC.Fir.eval P k ρ J (if b then kTrue else kFalse) := by
  rw [IxCC.Fir.eval]
  rw [hx]
  cases b with
  | true =>
    simp [firBoolVal, IxCC.Fir.Val.asCtor, IxCC.Fir.evalAlts]
  | false =>
    have hne : cTrue.key ≠ cFalse.key := hp.keyNe.symm
    simp [firBoolVal, IxCC.Fir.Val.asCtor, IxCC.Fir.evalAlts, hne]

/-! ### Exact `evalRhs` Lemmas for Binary `Nat` Primitives -/

theorem evalRhs_natPow {P : Program} {ρ : Env} {a b : Arg} {m n : Nat}
    (ha : a.eval ρ = some (.lit (.nat m))) (hb : b.eval ρ = some (.lit (.nat n))) :
    IxCC.Fir.evalRhs P ρ (.prim .natPow [a, b]) = .ok (.lit (.nat (m ^ n))) := by
  simp [IxCC.Fir.evalRhs, IxCC.Fir.evalArgs, ha, hb, IxCC.Fir.primResult, IxCC.Fir.natArgs,
    IxCC.Lam.Prim.sem, IxCC.Lam.Prim.sem.srcOp, IxCC.Src.PrimOp.eval2]

theorem evalRhs_natAdd {P : Program} {ρ : Env} {a b : Arg} {m n : Nat}
    (ha : a.eval ρ = some (.lit (.nat m))) (hb : b.eval ρ = some (.lit (.nat n))) :
    IxCC.Fir.evalRhs P ρ (.prim .natAdd [a, b]) = .ok (.lit (.nat (m + n))) := by
  simp [IxCC.Fir.evalRhs, IxCC.Fir.evalArgs, ha, hb, IxCC.Fir.primResult, IxCC.Fir.natArgs,
    IxCC.Lam.Prim.sem, IxCC.Lam.Prim.sem.srcOp, IxCC.Src.PrimOp.eval2]

theorem evalRhs_natSub {P : Program} {ρ : Env} {a b : Arg} {m n : Nat}
    (ha : a.eval ρ = some (.lit (.nat m))) (hb : b.eval ρ = some (.lit (.nat n))) :
    IxCC.Fir.evalRhs P ρ (.prim .natSub [a, b]) = .ok (.lit (.nat (m - n))) := by
  simp [IxCC.Fir.evalRhs, IxCC.Fir.evalArgs, ha, hb, IxCC.Fir.primResult, IxCC.Fir.natArgs,
    IxCC.Lam.Prim.sem, IxCC.Lam.Prim.sem.srcOp, IxCC.Src.PrimOp.eval2]

theorem evalRhs_natMul {P : Program} {ρ : Env} {a b : Arg} {m n : Nat}
    (ha : a.eval ρ = some (.lit (.nat m))) (hb : b.eval ρ = some (.lit (.nat n))) :
    IxCC.Fir.evalRhs P ρ (.prim .natMul [a, b]) = .ok (.lit (.nat (m * n))) := by
  simp [IxCC.Fir.evalRhs, IxCC.Fir.evalArgs, ha, hb, IxCC.Fir.primResult, IxCC.Fir.natArgs,
    IxCC.Lam.Prim.sem, IxCC.Lam.Prim.sem.srcOp, IxCC.Src.PrimOp.eval2]

theorem evalRhs_natDiv {P : Program} {ρ : Env} {a b : Arg} {m n : Nat}
    (ha : a.eval ρ = some (.lit (.nat m))) (hb : b.eval ρ = some (.lit (.nat n))) :
    IxCC.Fir.evalRhs P ρ (.prim .natDiv [a, b]) = .ok (.lit (.nat (m / n))) := by
  simp [IxCC.Fir.evalRhs, IxCC.Fir.evalArgs, ha, hb, IxCC.Fir.primResult, IxCC.Fir.natArgs,
    IxCC.Lam.Prim.sem, IxCC.Lam.Prim.sem.srcOp, IxCC.Src.PrimOp.eval2]
  cases n <;> simp

theorem evalRhs_natMod {P : Program} {ρ : Env} {a b : Arg} {m n : Nat}
    (ha : a.eval ρ = some (.lit (.nat m))) (hb : b.eval ρ = some (.lit (.nat n))) :
    IxCC.Fir.evalRhs P ρ (.prim .natMod [a, b]) = .ok (.lit (.nat (m % n))) := by
  simp [IxCC.Fir.evalRhs, IxCC.Fir.evalArgs, ha, hb, IxCC.Fir.primResult, IxCC.Fir.natArgs,
    IxCC.Lam.Prim.sem, IxCC.Lam.Prim.sem.srcOp, IxCC.Src.PrimOp.eval2]
  cases n <;> simp

theorem evalRhs_natBeq {P : Program} {cFalse cTrue : CtorInfo}
    (hp : FirBoolPins P cFalse cTrue) {ρ : Env} {a b : Arg} {m n : Nat}
    (ha : a.eval ρ = some (.lit (.nat m))) (hb : b.eval ρ = some (.lit (.nat n))) :
    IxCC.Fir.evalRhs P ρ (.prim .natBeq [a, b]) = .ok (firBoolVal cFalse cTrue (Nat.beq m n)) := by
  have hbeq : (m == n) = Nat.beq m n := by
    apply Bool.eq_iff_iff.mpr
    simp [Nat.beq_eq]
  simp [IxCC.Fir.evalRhs, IxCC.Fir.evalArgs, ha, hb, IxCC.Fir.primResult, IxCC.Fir.natArgs,
    IxCC.Lam.Prim.sem, IxCC.Lam.Prim.sem.srcOp, IxCC.Src.PrimOp.eval2, hbeq,
    boolVal_eq_of_pins hp, IxCC.Sem.Result.ofOption]

theorem evalRhs_natBle {P : Program} {cFalse cTrue : CtorInfo}
    (hp : FirBoolPins P cFalse cTrue) {ρ : Env} {a b : Arg} {m n : Nat}
    (ha : a.eval ρ = some (.lit (.nat m))) (hb : b.eval ρ = some (.lit (.nat n))) :
    IxCC.Fir.evalRhs P ρ (.prim .natBle [a, b]) = .ok (firBoolVal cFalse cTrue (Nat.ble m n)) := by
  have hble : decide (m ≤ n) = Nat.ble m n := by
    apply Bool.eq_iff_iff.mpr
    exact ⟨fun h => Nat.ble_eq_true_of_le (of_decide_eq_true h),
           fun h => decide_eq_true (Nat.le_of_ble_eq_true h)⟩
  simp [IxCC.Fir.evalRhs, IxCC.Fir.evalArgs, ha, hb, IxCC.Fir.primResult, IxCC.Fir.natArgs,
    IxCC.Lam.Prim.sem, IxCC.Lam.Prim.sem.srcOp, IxCC.Src.PrimOp.eval2, hble,
    boolVal_eq_of_pins hp, IxCC.Sem.Result.ofOption]

theorem evalRhs_natBlt {P : Program} {cFalse cTrue : CtorInfo}
    (hp : FirBoolPins P cFalse cTrue) {ρ : Env} {a b : Arg} {m n : Nat}
    (ha : a.eval ρ = some (.lit (.nat m))) (hb : b.eval ρ = some (.lit (.nat n))) :
    IxCC.Fir.evalRhs P ρ (.prim .natBlt [a, b]) = .ok (firBoolVal cFalse cTrue (Nat.blt m n)) := by
  have hblt : decide (m < n) = Nat.blt m n := by
    apply Bool.eq_iff_iff.mpr
    exact ⟨fun h => Nat.ble_eq_true_of_le (of_decide_eq_true h),
           fun h => decide_eq_true (Nat.le_of_ble_eq_true h)⟩
  simp [IxCC.Fir.evalRhs, IxCC.Fir.evalArgs, ha, hb, IxCC.Fir.primResult, IxCC.Fir.natArgs,
    IxCC.Lam.Prim.sem, hblt, boolVal_eq_of_pins hp, IxCC.Sem.Result.ofOption]

/-- Emit a Fir return statement matching either a Boolean `CtorInfo` layout (`firBoolVal`) or a
field-`Nat` Boolean layout (`1` / `0`), consuming **0 ticks**. -/
def firReturnBoolCode (cFalse cTrue : CtorInfo) (asFieldNat : Bool) (bVar : IxCC.Fir.Var) : Code :=
  if asFieldNat then
    .case bVar [.mk cTrue.key (.ret (.lit (.nat 1))), .mk cFalse.key (.ret (.lit (.nat 0)))] none
  else
    .ret (.var bVar)

theorem firEval_returnBoolCode_enum {P : Program} {k : Nat} {ρ : Env} {J : List IxCC.Fir.JEntry}
    {cFalse cTrue : CtorInfo} {bVar : IxCC.Fir.Var} {b : Bool}
    (hx : ρ.get? bVar = some (firBoolVal cFalse cTrue b)) :
    IxCC.Fir.eval P k ρ J (firReturnBoolCode cFalse cTrue false bVar) =
      .ok (firBoolVal cFalse cTrue b) := by
  simp only [firReturnBoolCode, Bool.false_eq_true, ↓reduceIte]
  exact firEval_ret_var hx

theorem firEval_returnBoolCode_field {P : Program} {k : Nat} {ρ : Env} {J : List IxCC.Fir.JEntry}
    {cFalse cTrue : CtorInfo} {bVar : IxCC.Fir.Var} {b : Bool}
    (hp : FirBoolPins P cFalse cTrue)
    (hx : ρ.get? bVar = some (firBoolVal cFalse cTrue b)) :
    IxCC.Fir.eval P k ρ J (firReturnBoolCode cFalse cTrue true bVar) =
      .ok (.lit (.nat (if b then 1 else 0))) := by
  simp only [firReturnBoolCode, ↓reduceIte]
  rw [firEval_case_bool hp hx]
  cases b <;> exact firEval_ret_lit

/-- Helper predicate tying a `BoolBigOutAdapter`'s `firBool` to `firReturnBoolCode`. -/
def FirBoolOutMatches {F : Type} [Field F] [DecidableEq F]
    {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {world : World F} {rOut : BigRep}
    (bOut : BoolBigOutAdapter (F := F) P cert plan world rOut)
    (cFalse cTrue : CtorInfo) (asFieldNat : Bool) : Prop :=
  ∀ b : Bool, bOut.firBool b =
    if asFieldNat then .lit (.nat (if b then 1 else 0)) else firBoolVal cFalse cTrue b

theorem firBoolOutMatches_ofNat {F : Type} [Field F] [DecidableEq F]
    {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {world : World F}
    {bOut : Nat} (hb : 2 ≤ bOut) (cFalse cTrue : CtorInfo) :
    FirBoolOutMatches (BoolBigOutAdapter.ofNat (F := F) (P := P) (cert := cert) (plan := plan)
      (world := world) hb) cFalse cTrue true := by
  intro b
  cases b <;> rfl

theorem firEval_returnBoolCode {F : Type} [Field F] [DecidableEq F]
    {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {world : World F} {rOut : BigRep}
    {bOut : BoolBigOutAdapter (F := F) P cert plan world rOut}
    {k : Nat} {ρ : Env} {J : List IxCC.Fir.JEntry}
    {cFalse cTrue : CtorInfo} {asFieldNat : Bool} {bVar : IxCC.Fir.Var} {b : Bool}
    (hp : FirBoolPins P cFalse cTrue)
    (hm : FirBoolOutMatches bOut cFalse cTrue asFieldNat)
    (hx : ρ.get? bVar = some (firBoolVal cFalse cTrue b)) :
    IxCC.Fir.eval P k ρ J (firReturnBoolCode cFalse cTrue asFieldNat bVar) = .ok (bOut.firBool b) := by
  rw [hm b]
  cases asFieldNat with
  | false => simpa using firEval_returnBoolCode_enum hx
  | true => simpa using firEval_returnBoolCode_field hp hx

/-! ## Section 2: Concrete Fir `Code` & Exact `k = 1` Tick `CertifiedBindingEntry` Builders (O(1) Bindings) -/

section ConcreteO1Bindings

variable {F : Type} [Field F] [DecidableEq F]

/-! ### 2.1 `ixvm.prim.bitvec_to_nat` (`k = 1` tick) -/

/-- Canonical 0-call Fir body for `ixvm.prim.bitvec_to_nat w n = n % 2^w` (params `[0, 1]`). -/
def firCodeBitVecToNat : Code :=
  .bind 2 (.prim .natPow [.lit (.nat 2), .var 0])
    (.bind 3 (.prim .natMod [.var 1, .var 2])
      (.ret (.var 3)))

/-- **Exact `k = 1` tick `IxCC.Fir.run` simulation for `ixvm.prim.bitvec_to_nat`.** -/
theorem firRun_bitVecToNat {P : Program} {g : FunId} {fd : Fun} {r0 r1 : IxCC.Fir.Rep}
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : fd.body = firCodeBitVecToNat)
    (w n : Nat) :
    IxCC.Fir.run P 1 g [.lit (.nat w), .lit (.nat n)] =
      .ok (.lit (.nat (Ix.Kernel.primBitVecToNat w n))) := by
  rw [firRun_unfold hfun (by simp [hparams]), hparams, hbody]
  dsimp only [List.map, IxCC.Fir.bindAll, firCodeBitVecToNat]
  rw [firEval_bind_prim (evalRhs_natPow (m := 2) (n := w) rfl
        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]))]
  rw [firEval_bind_prim (evalRhs_natMod (m := n) (n := 2 ^ w)
        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert])
        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]))]
  exact firEval_ret_var (by simp [IxCC.Src.NatMap.get?_insert]; rfl)

/-- **Zero-`hBody` Concrete `CertifiedBindingEntry` for `ixvm.prim.bitvec_to_nat` (`k = 1` tick).** -/
def concreteEntry_bitVecToNat {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {fd : Fun} {wNm nNm : String}
    {slope slack maxDepth : Nat} {rW rN rOut : BigRep} {r0 r1 : IxCC.Fir.Rep}
    (hSlack : 1 ≤ slack)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : fd.body = firCodeBitVecToNat)
    (fc : Gadgets.FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (lW : LimbsBigInAdapter (F := F) P cert plan s.world rW)
    (lN : LimbsBigInAdapter (F := F) P cert plan s.world rN)
    (lOut : LimbsBigOutAdapter (F := F) P cert plan s.world rOut)
    (hwn : wNm ≠ nNm)
    (hwf : WorldHasFn s.world (qualified (funName g)) [wNm, nNm]
      (lOut.wrapExpr (.call "KernelPrim::bitvec_to_nat" (some []) [lW.unwrapExpr wNm, lN.unwrapExpr nNm])))
    (hParam : ∀ fd', P.fun? g = some fd' → paramBigReps cert plan (bigFast P cert) g fd' = [rW, rN])
    (hRet : retBigRep cert plan (bigFast P cert) g = rOut) :
    CertifiedBindingEntry P cert plan s slope slack maxDepth .primBitVecToNat :=
  CertifiedBindingEntry.ofBitVecToNat fc hchk lW lN lOut hwn hwf hParam hRet
    fun w n => ⟨1, hSlack, firRun_bitVecToNat hfun hparams hbody w n⟩

/-! ### 2.2 `ixvm.prim.bitvec_ult` (`k = 1` tick) -/

/-- Canonical 0-call Fir body for `ixvm.prim.bitvec_ult w l r` (params `[0, 1, 2]`). -/
def firCodeBitVecUlt (cFalse cTrue : CtorInfo) (asFieldNat : Bool) : Code :=
  .bind 3 (.prim .natPow [.lit (.nat 2), .var 0])
    (.bind 4 (.prim .natMod [.var 1, .var 3])
      (.bind 5 (.prim .natMod [.var 2, .var 3])
        (.bind 6 (.prim .natBlt [.var 4, .var 5])
          (firReturnBoolCode cFalse cTrue asFieldNat 6))))

/-- **Adapter-free `k = 1` tick `IxCC.Fir.run` simulation for `ixvm.prim.bitvec_ult`.** -/
theorem firRun_bitVecUlt_raw {P : Program} {g : FunId} {fd : Fun}
    {cFalse cTrue : CtorInfo} {asFieldNat : Bool} {r0 r1 r2 : IxCC.Fir.Rep}
    (hp : FirBoolPins P cFalse cTrue)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0), (1, r1), (2, r2)])
    (hbody : fd.body = firCodeBitVecUlt cFalse cTrue asFieldNat)
    (w l r_ : Nat) :
    IxCC.Fir.run P 1 g [.lit (.nat w), .lit (.nat l), .lit (.nat r_)] =
      .ok (if asFieldNat then .lit (.nat (if Ix.Kernel.primBitVecUlt w l r_ then 1 else 0))
           else firBoolVal cFalse cTrue (Ix.Kernel.primBitVecUlt w l r_)) := by
  rw [firRun_unfold hfun (by simp [hparams]), hparams, hbody]
  dsimp only [List.map, IxCC.Fir.bindAll, firCodeBitVecUlt]
  rw [firEval_bind_prim (evalRhs_natPow (m := 2) (n := w) rfl
        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]))]
  rw [firEval_bind_prim (evalRhs_natMod (m := l) (n := 2 ^ w)
        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert])
        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]))]
  rw [firEval_bind_prim (evalRhs_natMod (m := r_) (n := 2 ^ w)
        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert])
        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]))]
  rw [firEval_bind_prim (evalRhs_natBlt hp (m := l % 2 ^ w) (n := r_ % 2 ^ w)
        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert])
        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]))]
  unfold firReturnBoolCode
  cases asFieldNat with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact firEval_ret_var (by simp [IxCC.Src.NatMap.get?_insert_self]; rfl)
  | true =>
    simp only [↓reduceIte]
    rw [firEval_case_bool (b := Ix.Kernel.primBitVecUlt w l r_) hp (by simp [IxCC.Src.NatMap.get?_insert_self]; rfl)]
    cases Ix.Kernel.primBitVecUlt w l r_ <;> exact firEval_ret_lit

/-- **Exact `k = 1` tick `IxCC.Fir.run` simulation for `ixvm.prim.bitvec_ult`.** -/
theorem firRun_bitVecUlt {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {world : World F}
    {rOut : BigRep} {bOut : BoolBigOutAdapter (F := F) P cert plan world rOut}
    {g : FunId} {fd : Fun} {cFalse cTrue : CtorInfo} {asFieldNat : Bool}
    {r0 r1 r2 : IxCC.Fir.Rep}
    (hp : FirBoolPins P cFalse cTrue)
    (hm : FirBoolOutMatches bOut cFalse cTrue asFieldNat)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0), (1, r1), (2, r2)])
    (hbody : fd.body = firCodeBitVecUlt cFalse cTrue asFieldNat)
    (w l r_ : Nat) :
    IxCC.Fir.run P 1 g [.lit (.nat w), .lit (.nat l), .lit (.nat r_)] =
      .ok (bOut.firBool (Ix.Kernel.primBitVecUlt w l r_)) := by
  rw [hm]
  exact firRun_bitVecUlt_raw hp hfun hparams hbody w l r_

/-- **Zero-`hBody` Concrete `CertifiedBindingEntry` for `ixvm.prim.bitvec_ult` (`k = 1` tick).** -/
def concreteEntry_bitVecUlt {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {fd : Fun} {wNm lNm rNm : String}
    {slope slack maxDepth : Nat} {rW rL rR rOut : BigRep}
    {cFalse cTrue : CtorInfo} {asFieldNat : Bool} {r0 r1 r2 : IxCC.Fir.Rep}
    (hSlack : 1 ≤ slack)
    (hp : FirBoolPins P cFalse cTrue)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0), (1, r1), (2, r2)])
    (hbody : fd.body = firCodeBitVecUlt cFalse cTrue asFieldNat)
    (fc : Gadgets.FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (lW : LimbsBigInAdapter (F := F) P cert plan s.world rW)
    (lL : LimbsBigInAdapter (F := F) P cert plan s.world rL)
    (lR : LimbsBigInAdapter (F := F) P cert plan s.world rR)
    (bOut : BoolBigOutAdapter (F := F) P cert plan s.world rOut)
    (hm : FirBoolOutMatches bOut cFalse cTrue asFieldNat)
    (hwl : wNm ≠ lNm) (hwr : wNm ≠ rNm) (hlr : lNm ≠ rNm)
    (hwf : WorldHasFn s.world (qualified (funName g)) [wNm, lNm, rNm]
      (bOut.wrapExpr (.call "KernelPrim::bitvec_ult" (some [])
        [lW.unwrapExpr wNm, lL.unwrapExpr lNm, lR.unwrapExpr rNm])))
    (hParam : ∀ fd', P.fun? g = some fd' → paramBigReps cert plan (bigFast P cert) g fd' = [rW, rL, rR])
    (hRet : retBigRep cert plan (bigFast P cert) g = rOut) :
    CertifiedBindingEntry P cert plan s slope slack maxDepth .primBitVecUlt :=
  CertifiedBindingEntry.ofBitVecUlt fc hchk lW lL lR bOut hwl hwr hlr hwf hParam hRet
    fun w l r_ => ⟨1, hSlack, firRun_bitVecUlt hp hm hfun hparams hbody w l r_⟩

/-! ### 2.3 `ixvm.bytes.byte_crumbs4` (`k = 1` tick) -/

/-- Canonical 0-call Fir body for `ixvm.bytes.byte_crumbs4` (param `[0]`). -/
def firCodeByteCrumbs4 (cOut : CtorInfo) : Code :=
  .bind 1 (.prim .natMod [.var 0, .lit (.nat 4)])
    (.bind 2 (.prim .natDiv [.var 0, .lit (.nat 4)])
      (.bind 3 (.prim .natMod [.var 2, .lit (.nat 4)])
        (.bind 4 (.prim .natDiv [.var 0, .lit (.nat 16)])
          (.bind 5 (.prim .natMod [.var 4, .lit (.nat 4)])
            (.bind 6 (.prim .natDiv [.var 0, .lit (.nat 64)])
              (.bind 7 (.prim .natMod [.var 6, .lit (.nat 4)])
                (.bind 8 (.ctor cOut [.var 1, .var 3, .var 5, .var 7])
                  (.ret (.var 8)))))))))

/-- **Exact `k = 1` tick `IxCC.Fir.run` simulation for `ixvm.bytes.byte_crumbs4`.** -/
theorem firRun_byteCrumbs4 {P : Program} {g : FunId} {fd : Fun} {cOut : CtorInfo}
    {r0 : IxCC.Fir.Rep}
    (hAr : cOut.arity = 4)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0)])
    (hbody : fd.body = firCodeByteCrumbs4 cOut)
    (n : Nat) :
    IxCC.Fir.run P 1 g [.lit (.nat n)] =
      .ok (firQuad4 cOut (n % 4) ((n / 4) % 4) ((n / 16) % 4) ((n / 64) % 4)) := by
  rw [firRun_unfold hfun (by simp [hparams]), hparams, hbody]
  dsimp only [List.map, IxCC.Fir.bindAll, firCodeByteCrumbs4]
  rw [firEval_bind_prim (evalRhs_natMod (m := n) (n := 4)
        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
  rw [firEval_bind_prim (evalRhs_natDiv (m := n) (n := 4)
        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
  rw [firEval_bind_prim (evalRhs_natMod (m := n / 4) (n := 4)
        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
  rw [firEval_bind_prim (evalRhs_natDiv (m := n) (n := 16)
        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
  rw [firEval_bind_prim (evalRhs_natMod (m := n / 16) (n := 4)
        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
  rw [firEval_bind_prim (evalRhs_natDiv (m := n) (n := 64)
        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
  rw [firEval_bind_prim (evalRhs_natMod (m := n / 64) (n := 4)
        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
  rw [firEval_bind_ctor
        (vs := [.lit (.nat (n % 4)), .lit (.nat ((n / 4) % 4)),
                .lit (.nat ((n / 16) % 4)), .lit (.nat ((n / 64) % 4))])
        (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert])
        (by simp [hAr])]
  exact firEval_ret_var (by simp [IxCC.Src.NatMap.get?_insert]; rfl)

/-- **Zero-`hBody` Concrete `CertifiedBindingEntry` for `ixvm.bytes.byte_crumbs4` (`k = 1` tick).** -/
def concreteEntry_byteCrumbs4 {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {fd : Fun} {argNm : String}
    {slope slack maxDepth : Nat} {rIn : Rep} {dOut idx b : Nat} {cOut : CtorInfo}
    {entry : IxCC.Lam.CtorInfo} {r0 : IxCC.Fir.Rep}
    (hSlack : 1 ≤ slack)
    (hAr : cOut.arity = 4)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0)])
    (hbody : fd.body = firCodeByteCrumbs4 cOut)
    (fc : Gadgets.FieldCompatible F) (hchk : checkBytesPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hlay : QuadFieldLayout P cert dOut cOut idx entry b)
    (hIn : rIn = .w8 ∨ ∃ bIn, rIn = .nat bIn)
    (hwf : WorldHasFn s.world (qualified (funName g)) [argNm]
      (wrapQuadBody (F := F) dOut (Lower.ctorNameOf idx cOut.key)
        (dataIsPtr P cert (scanFeatures P) dOut)
        (.call "BytesPrim::byte_crumbs4" (some []) [.var argNm])))
    (hParam : ∀ fd', P.fun? g = some fd' → funParamReps P cert g fd' = [rIn])
    (hRet : funRetRep P cert g = .data dOut) :
    CertifiedBindingEntry P cert plan s slope slack maxDepth .bytesByteCrumbs4 :=
  CertifiedBindingEntry.ofByteCrumbs4 fc hchk hslots hlay hIn hwf hParam hRet
    fun n _ => ⟨1, hSlack, firRun_byteCrumbs4 hAr hfun hparams hbody n⟩

/-! ### 2.4 `ixvm.bytes.digest_words_eq` (`k = 1` tick) -/

/-- Short-circuiting 8-word structural equality check in 0-call Fir code (params `[0, 1]`). -/
def firCodeDigestWordsEqAux (ck : IxCC.Key.CtorKey) (cFalse cTrue : CtorInfo)
    (retTrue retFalse : Code) : Nat → Code
  | 0 => retTrue
  | n + 1 =>
    let idx := 7 - n
    let va := 10 + 3 * idx
    let vb := 11 + 3 * idx
    let ve := 12 + 3 * idx
    .bind va (.proj 0 ck idx)
      (.bind vb (.proj 1 ck idx)
        (.bind ve (.prim .natBeq [.var va, .var vb])
          (.case ve
            [ .mk cTrue.key (firCodeDigestWordsEqAux ck cFalse cTrue retTrue retFalse n)
            , .mk cFalse.key retFalse ]
            none)))

/-- Canonical 0-call Fir body for `ixvm.bytes.digest_words_eq` (params `[0, 1]`). -/
def firCodeDigestWordsEq (ck : IxCC.Key.CtorKey) (cFalse cTrue : CtorInfo)
    (asFieldNat : Bool) : Code :=
  let retT : Code :=
    if asFieldNat then .ret (.lit (.nat 1))
    else .bind 2 (.ctor cTrue []) (.ret (.var 2))
  let retF : Code :=
    if asFieldNat then .ret (.lit (.nat 0))
    else .bind 2 (.ctor cFalse []) (.ret (.var 2))
  firCodeDigestWordsEqAux ck cFalse cTrue retT retF 8

private theorem firEval_digestWordsEq_ret {P : Program} {k : Nat} {ρ : Env} {J : List IxCC.Fir.JEntry}
    {cFalse cTrue : CtorInfo} {asFieldNat : Bool} (hp : FirBoolPins P cFalse cTrue) :
    IxCC.Fir.eval P k ρ J
      (if asFieldNat then .ret (.lit (.nat 1)) else .bind 2 (.ctor cTrue []) (.ret (.var 2))) =
      .ok (if asFieldNat then .lit (.nat 1) else firBoolVal cFalse cTrue true) ∧
    IxCC.Fir.eval P k ρ J
      (if asFieldNat then .ret (.lit (.nat 0)) else .bind 2 (.ctor cFalse []) (.ret (.var 2))) =
      .ok (if asFieldNat then .lit (.nat 0) else firBoolVal cFalse cTrue false) := by
  cases asFieldNat with
  | true =>
    simp only [↓reduceIte]
    exact ⟨firEval_ret_lit, firEval_ret_lit⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, firBoolVal]
    constructor
    · rw [firEval_bind_ctor (vs := []) rfl (by simp [hp.trueArity])]
      exact firEval_ret_var (by simp [IxCC.Src.NatMap.get?_insert_self])
    · rw [firEval_bind_ctor (vs := []) rfl (by simp [hp.falseArity])]
      exact firEval_ret_var (by simp [IxCC.Src.NatMap.get?_insert_self])

private theorem firEval_digestWordsEqAux {P : Program} {k : Nat} {J : List IxCC.Fir.JEntry}
    {ck : IxCC.Key.CtorKey} {cFalse cTrue cA cB : CtorInfo} {nsA nsB : List Nat}
    {retTrue retFalse : Code} {vTrue vFalse : Val}
    (hp : FirBoolPins P cFalse cTrue)
    (hA : cA.key = ck) (hB : cB.key = ck)
    (hlA : nsA.length = 8) (hlB : nsB.length = 8)
    (hRetT : ∀ ρ', IxCC.Fir.eval P k ρ' J retTrue = .ok vTrue)
    (hRetF : ∀ ρ', IxCC.Fir.eval P k ρ' J retFalse = .ok vFalse) :
    ∀ (n : Nat), n ≤ 8 → ∀ (ρ : Env),
      ρ.get? 0 = some (firDigestWordsNat cA nsA) →
      ρ.get? 1 = some (firDigestWordsNat cB nsB) →
      IxCC.Fir.eval P k ρ J (firCodeDigestWordsEqAux ck cFalse cTrue retTrue retFalse n) =
        .ok (if decide (nsA.drop (8 - n) = nsB.drop (8 - n)) then vTrue else vFalse)
  | 0, _, ρ, _, _ => by
    have h1 : nsA.drop 8 = [] := List.drop_eq_nil_of_le (by omega)
    have h2 : nsB.drop 8 = [] := List.drop_eq_nil_of_le (by omega)
    simp only [firCodeDigestWordsEqAux, Nat.sub_zero, h1, h2, decide_true, ↓reduceIte]
    exact hRetT ρ
  | n + 1, hn, ρ, h0, h1 => by
    have hidx : 7 - n < 8 := by omega
    have hidxA : 7 - n < nsA.length := by omega
    have hidxB : 7 - n < nsB.length := by omega
    unfold firCodeDigestWordsEqAux
    dsimp only
    have hProjA : (nsA.map fun x => Val.lit (.nat x))[7 - n]? = some (.lit (.nat (nsA[7 - n]'hidxA))) := by
      rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_map]
    have hProjB : (nsB.map fun x => Val.lit (.nat x))[7 - n]? = some (.lit (.nat (nsB[7 - n]'hidxB))) := by
      rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_map]
    rw [firEval_bind_proj h0 hA hProjA]
    have h1' : (ρ.insert (10 + 3 * (7 - n)) (.lit (.nat (nsA[7 - n]'hidxA)))).get? 1 =
        some (firDigestWordsNat cB nsB) := by
      rw [IxCC.Src.NatMap.get?_insert_ne _ _ (by omega)]; exact h1
    rw [firEval_bind_proj h1' hB hProjB]
    have hva : (Arg.var (10 + 3 * (7 - n))).eval
        ((ρ.insert (10 + 3 * (7 - n)) (.lit (.nat (nsA[7 - n]'hidxA)))).insert
          (11 + 3 * (7 - n)) (.lit (.nat (nsB[7 - n]'hidxB)))) =
        some (.lit (.nat (nsA[7 - n]'hidxA))) := by
      simp only [Arg.eval]
      rw [IxCC.Src.NatMap.get?_insert_ne _ _ (by omega), IxCC.Src.NatMap.get?_insert_self]
    have hvb : (Arg.var (11 + 3 * (7 - n))).eval
        ((ρ.insert (10 + 3 * (7 - n)) (.lit (.nat (nsA[7 - n]'hidxA)))).insert
          (11 + 3 * (7 - n)) (.lit (.nat (nsB[7 - n]'hidxB)))) =
        some (.lit (.nat (nsB[7 - n]'hidxB))) := by
      simp only [Arg.eval, IxCC.Src.NatMap.get?_insert_self]
    rw [firEval_bind_prim (evalRhs_natBeq hp hva hvb)]
    rw [firEval_case_bool (b := Nat.beq (nsA[7 - n]'hidxA) (nsB[7 - n]'hidxB)) hp
          (by simp [IxCC.Src.NatMap.get?_insert_self])]
    have hDropA : nsA.drop (8 - (n + 1)) = (nsA[7 - n]'hidxA) :: nsA.drop (8 - n) := by
      have hsub1 : 8 - (n + 1) = 7 - n := by omega
      have hsub2 : 8 - n = (7 - n) + 1 := by omega
      rw [hsub1, hsub2, List.drop_eq_getElem_cons hidxA]
    have hDropB : nsB.drop (8 - (n + 1)) = (nsB[7 - n]'hidxB) :: nsB.drop (8 - n) := by
      have hsub1 : 8 - (n + 1) = 7 - n := by omega
      have hsub2 : 8 - n = (7 - n) + 1 := by omega
      rw [hsub1, hsub2, List.drop_eq_getElem_cons hidxB]
    cases heq : Nat.beq (nsA[7 - n]'hidxA) (nsB[7 - n]'hidxB) with
    | true =>
      have hValEq : nsA[7 - n]'hidxA = nsB[7 - n]'hidxB := Nat.eq_of_beq_eq_true heq
      simp only [↓reduceIte]
      have hRec := firEval_digestWordsEqAux hp hA hB hlA hlB hRetT hRetF n (by omega)
        (((ρ.insert (10 + 3 * (7 - n)) (.lit (.nat (nsA[7 - n]'hidxA)))).insert
          (11 + 3 * (7 - n)) (.lit (.nat (nsB[7 - n]'hidxB)))).insert
          (12 + 3 * (7 - n)) (firBoolVal cFalse cTrue true))
        (by
          rw [IxCC.Src.NatMap.get?_insert_ne _ _ (by omega),
              IxCC.Src.NatMap.get?_insert_ne _ _ (by omega),
              IxCC.Src.NatMap.get?_insert_ne _ _ (by omega)]
          exact h0)
        (by
          rw [IxCC.Src.NatMap.get?_insert_ne _ _ (by omega),
              IxCC.Src.NatMap.get?_insert_ne _ _ (by omega),
              IxCC.Src.NatMap.get?_insert_ne _ _ (by omega)]
          exact h1)
      rw [hRec, hDropA, hDropB, hValEq]
      simp only [List.cons.injEq, true_and]
    | false =>
      have hValNe : nsA[7 - n]'hidxA ≠ nsB[7 - n]'hidxB := by
        intro hEq; rw [hEq, Nat.beq_refl] at heq; cases heq
      simp only [Bool.false_eq_true, ↓reduceIte, hDropA, hDropB, List.cons.injEq, hValNe, false_and,
        decide_false]
      exact hRetF _

/-- **Adapter-free `k = 1` tick `IxCC.Fir.run` simulation for `ixvm.bytes.digest_words_eq`.** -/
theorem firRun_digestWordsEq_raw {P : Program} {g : FunId} {fd : Fun}
    {ck : IxCC.Key.CtorKey} {cFalse cTrue cA cB : CtorInfo}
    {asFieldNat : Bool} {r0 r1 : IxCC.Fir.Rep} {nsA nsB : List Nat}
    (hp : FirBoolPins P cFalse cTrue)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : fd.body = firCodeDigestWordsEq ck cFalse cTrue asFieldNat)
    (hA : cA.key = ck) (hB : cB.key = ck)
    (hlA : nsA.length = 8) (hlB : nsB.length = 8) :
    IxCC.Fir.run P 1 g [firDigestWordsNat cA nsA, firDigestWordsNat cB nsB] =
      .ok (if asFieldNat then .lit (.nat (if decide (nsA = nsB) then 1 else 0))
           else firBoolVal cFalse cTrue (decide (nsA = nsB))) := by
  rw [firRun_unfold hfun (by simp [hparams]), hparams, hbody]
  dsimp only [List.map, IxCC.Fir.bindAll, firCodeDigestWordsEq]
  have hAux := firEval_digestWordsEqAux (P := P) (k := 0) (J := []) hp hA hB hlA hlB
    (vTrue := if asFieldNat then .lit (.nat 1) else firBoolVal cFalse cTrue true)
    (vFalse := if asFieldNat then .lit (.nat 0) else firBoolVal cFalse cTrue false)
    (fun ρ' => (firEval_digestWordsEq_ret (ρ := ρ') (asFieldNat := asFieldNat) hp).1)
    (fun ρ' => (firEval_digestWordsEq_ret (ρ := ρ') (asFieldNat := asFieldNat) hp).2)
    8 (Nat.le_refl 8)
    ((IxCC.Src.NatMap.leaf.insert 0 (firDigestWordsNat cA nsA)).insert 1 (firDigestWordsNat cB nsB))
    (by simp [IxCC.Src.NatMap.get?_insert])
    (by simp [IxCC.Src.NatMap.get?_insert])
  rw [hAux]
  simp only [Nat.sub_self, List.drop_zero]
  cases decide (nsA = nsB) <;> simp

/-- **Exact `k = 1` tick `IxCC.Fir.run` simulation for `ixvm.bytes.digest_words_eq`.** -/
theorem firRun_digestWordsEq {P : Program} {cert : ShapeCert} {rBool : Rep}
    {LBool : BoolOutLayout P cert rBool}
    {g : FunId} {fd : Fun} {ck : IxCC.Key.CtorKey} {cFalse cTrue cA cB : CtorInfo}
    {asFieldNat : Bool} {r0 r1 : IxCC.Fir.Rep} {nsA nsB : List Nat}
    (hp : FirBoolPins P cFalse cTrue)
    (hLBool : ∀ b : Bool, LBool.firBool b =
      if asFieldNat then .lit (.nat (if b then 1 else 0)) else firBoolVal cFalse cTrue b)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : fd.body = firCodeDigestWordsEq ck cFalse cTrue asFieldNat)
    (hA : cA.key = ck) (hB : cB.key = ck)
    (hlA : nsA.length = 8) (hlB : nsB.length = 8) :
    IxCC.Fir.run P 1 g [firDigestWordsNat cA nsA, firDigestWordsNat cB nsB] =
      .ok (LBool.firBool (decide (nsA = nsB))) := by
  rw [hLBool]
  exact firRun_digestWordsEq_raw hp hfun hparams hbody hA hB hlA hlB

/-- **Zero-`hBody` Concrete `CertifiedBindingEntry` for `ixvm.bytes.digest_words_eq` (`k = 1` tick).** -/
def concreteEntry_digestWordsEq {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {fd : Fun} {aNm bNm : String}
    {slope slack maxDepth : Nat} {rBool : Rep} {dIn idx b : Nat} {cIn cFalse cTrue : CtorInfo}
    {entry : IxCC.Lam.CtorInfo} {asFieldNat : Bool} {r0 r1 : IxCC.Fir.Rep}
    (hSlack : 1 ≤ slack)
    (hp : FirBoolPins P cFalse cTrue)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : fd.body = firCodeDigestWordsEq cIn.key cFalse cTrue asFieldNat)
    (fc : Gadgets.FieldCompatible F) (hchk : checkBytesPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hlay : DigestWordsInLayout P cert dIn cIn idx entry b)
    (LBool : BoolOutLayout P cert rBool)
    (hLBool : ∀ b : Bool, LBool.firBool b =
      if asFieldNat then .lit (.nat (if b then 1 else 0)) else firBoolVal cFalse cTrue b)
    (hab : aNm ≠ bNm)
    (hbFresh : bNm ∉ (List.range 8).map fun i => s!"_bp_{"a"}_{i}")
    (hwf : WorldHasFn s.world (qualified (funName g)) [aNm, bNm]
      (bytesDigestWordsEqBody (F := F) LBool dIn (Lower.ctorNameOf idx cIn.key)
        (dataIsPtr P cert (scanFeatures P) dIn) aNm bNm))
    (hParam : ∀ fd', P.fun? g = some fd' → funParamReps P cert g fd' = [.data dIn, .data dIn])
    (hRet : funRetRep P cert g = rBool) :
    CertifiedBindingEntry P cert plan s slope slack maxDepth .bytesDigestWordsEq :=
  CertifiedBindingEntry.ofDigestWordsEq fc hchk hslots hlay LBool hab hbFresh hwf hParam hRet
    fun _ _ _ _ hA hB hlA hlB _ _ =>
      ⟨1, hSlack, firRun_digestWordsEq hp hLBool hfun hparams hbody hA hB hlA hlB⟩

/-! ### 2.5 Zero-Tick Join-Point Combinators for `SignedNat` & `Bool` Arithmetic -/

theorem firEval_jp_nonrec {P : Program} {k : Nat} {ρ : Env} {J : List IxCC.Fir.JEntry}
    {j : IxCC.Fir.JoinId} {ps : List IxCC.Fir.Var} {b c' : Code} :
    IxCC.Fir.eval P k ρ J (.jp j ps false b c') =
      IxCC.Fir.eval P k ρ
        ({ id := j, charged := false, env := ρ, params := ps, body := b, isRec := false } :: J) c' := by
  rw [IxCC.Fir.eval]

theorem firEval_jmp_head_nonrec {P : Program} {k : Nat} {ρ ρ0 : Env} {J : List IxCC.Fir.JEntry}
    {j : IxCC.Fir.JoinId} {ps : List IxCC.Fir.Var} {b : Code} {as : List Arg} {vs : List Val}
    (hev : IxCC.Fir.evalArgs ρ as = some vs) (hlen : vs.length = ps.length) :
    IxCC.Fir.eval P k ρ
      ({ id := j, charged := false, env := ρ0, params := ps, body := b, isRec := false } :: J)
      (.jmp j as) =
      IxCC.Fir.eval P k (IxCC.Fir.bindAll ρ0 ps vs) J b := by
  rw [IxCC.Fir.eval]
  have hlk : IxCC.Fir.lookupJ j
      ({ id := j, charged := false, env := ρ0, params := ps, body := b, isRec := false } :: J) =
      some ({ id := j, charged := false, env := ρ0, params := ps, body := b, isRec := false }, J) := by
    simp [IxCC.Fir.lookupJ]
  split
  · next e rest vs' heq1 heq2 =>
    rw [hlk] at heq1; rw [hev] at heq2
    cases heq1; cases heq2
    simp [hlen, IxCC.Fir.JEntry.after]
  · next hnone =>
    exfalso
    exact hnone _ _ _ hlk hev

theorem firEval_bind_proj2_0 {P : Program} {k : Nat} {ρ : Env} {J : List IxCC.Fir.JEntry}
    {x y : IxCC.Fir.Var} {ck : IxCC.Key.CtorKey} {c' : Code}
    {ci : CtorInfo} {v0 v1 : Val}
    (hy : ρ.get? y = some (.ctor ci [v0, v1])) (hck : ci.key = ck) :
    IxCC.Fir.eval P k ρ J (.bind x (.proj y ck 0) c') =
      IxCC.Fir.eval P k (ρ.insert x v0) J c' :=
  firEval_bind_proj hy hck rfl

theorem firEval_bind_proj2_1 {P : Program} {k : Nat} {ρ : Env} {J : List IxCC.Fir.JEntry}
    {x y : IxCC.Fir.Var} {ck : IxCC.Key.CtorKey} {c' : Code}
    {ci : CtorInfo} {v0 v1 : Val}
    (hy : ρ.get? y = some (.ctor ci [v0, v1])) (hck : ci.key = ck) :
    IxCC.Fir.eval P k ρ J (.bind x (.proj y ck 1) c') =
      IxCC.Fir.eval P k (ρ.insert x v1) J c' :=
  firEval_bind_proj hy hck rfl

theorem firEval_case_boolKey {P : Program} {k : Nat} {ρ : Env} {J : List IxCC.Fir.JEntry}
    {x : IxCC.Fir.Var} {cFalse cTrue cB : CtorInfo} {b : Bool} {kTrue kFalse : Code}
    (hp : FirBoolPins P cFalse cTrue)
    (hx : ρ.get? x = some (.ctor cB []))
    (hkey : cB.key = if b then cTrue.key else cFalse.key) :
    IxCC.Fir.eval P k ρ J (.case x [.mk cTrue.key kTrue, .mk cFalse.key kFalse] none) =
      IxCC.Fir.eval P k ρ J (if b then kTrue else kFalse) := by
  rw [IxCC.Fir.eval]
  rw [hx]
  cases b with
  | true =>
    simp [IxCC.Fir.Val.asCtor, IxCC.Fir.evalAlts, hkey]
  | false =>
    have hne : cTrue.key ≠ cFalse.key := hp.keyNe.symm
    simp [IxCC.Fir.Val.asCtor, IxCC.Fir.evalAlts, hkey, hne]

/-- Bind `outVar := firBoolVal cFalse cTrue (if Nat.beq mag 0 then false else neg)` in 0 ticks
(accepting any input Boolean constructor `cB` matching `cTrue.key` / `cFalse.key`). -/
def firCodeNormSign (cFalse cTrue : CtorInfo) (j : IxCC.Fir.JoinId)
    (negVar magVar zVar tmpVar outVar : IxCC.Fir.Var) (cont : Code) : Code :=
  .jp j [outVar] false cont
    (.bind zVar (.prim .natBeq [.var magVar, .lit (.nat 0)])
      (.case zVar
        [ .mk cTrue.key (.bind tmpVar (.ctor cFalse []) (.jmp j [.var tmpVar]))
        , .mk cFalse.key
            (.case negVar
              [ .mk cTrue.key (.bind tmpVar (.ctor cTrue []) (.jmp j [.var tmpVar]))
              , .mk cFalse.key (.bind tmpVar (.ctor cFalse []) (.jmp j [.var tmpVar])) ]
              none) ]
        none))

theorem firEval_normSign {P : Program} {k : Nat} {ρ : Env} {J : List IxCC.Fir.JEntry}
    {cFalse cTrue cB : CtorInfo} {j : IxCC.Fir.JoinId}
    {negVar magVar zVar tmpVar outVar : IxCC.Fir.Var} {cont : Code}
    {neg : Bool} {mag : Nat}
    (hp : FirBoolPins P cFalse cTrue)
    (hneg : ρ.get? negVar = some (.ctor cB []))
    (hkey : cB.key = if neg then cTrue.key else cFalse.key)
    (hmag : ρ.get? magVar = some (.lit (.nat mag)))
    (hneZNeg : zVar ≠ negVar) :
    IxCC.Fir.eval P k ρ J (firCodeNormSign cFalse cTrue j negVar magVar zVar tmpVar outVar cont) =
      IxCC.Fir.eval P k (ρ.insert outVar (firBoolVal cFalse cTrue (if Nat.beq mag 0 then false else neg))) J cont := by
  unfold firCodeNormSign
  rw [firEval_jp_nonrec]
  rw [firEval_bind_prim (evalRhs_natBeq hp (m := mag) (n := 0) (by simp [Arg.eval, hmag]) rfl)]
  rw [firEval_case_bool (b := Nat.beq mag 0) hp (by simp [IxCC.Src.NatMap.get?_insert_self])]
  cases hz : Nat.beq mag 0 with
  | true =>
    simp only [↓reduceIte]
    rw [firEval_bind_ctor (vs := []) rfl (by simp [hp.falseArity])]
    rw [firEval_jmp_head_nonrec (vs := [.ctor cFalse []])
          (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert_self]) rfl]
    rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hneg' : (ρ.insert zVar (firBoolVal cFalse cTrue false)).get? negVar = some (.ctor cB []) := by
      rw [IxCC.Src.NatMap.get?_insert_ne _ _ hneZNeg.symm]; exact hneg
    rw [firEval_case_boolKey hp hneg' hkey]
    cases neg with
    | true =>
      simp only [↓reduceIte]
      rw [firEval_bind_ctor (vs := []) rfl (by simp [hp.trueArity])]
      rw [firEval_jmp_head_nonrec (vs := [.ctor cTrue []])
            (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert_self]) rfl]
      rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [firEval_bind_ctor (vs := []) rfl (by simp [hp.falseArity])]
      rw [firEval_jmp_head_nonrec (vs := [.ctor cFalse []])
            (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert_self]) rfl]
      rfl

/-- Bind `outVar := firBoolVal cFalse cTrue (boolEqFO a b)` in 0 ticks. -/
def firCodeBoolEq (cFalse cTrue : CtorInfo) (j : IxCC.Fir.JoinId)
    (aVar bVar tmpVar outVar : IxCC.Fir.Var) (cont : Code) : Code :=
  .jp j [outVar] false cont
    (.case aVar
      [ .mk cTrue.key
          (.case bVar
            [ .mk cTrue.key (.bind tmpVar (.ctor cTrue []) (.jmp j [.var tmpVar]))
            , .mk cFalse.key (.bind tmpVar (.ctor cFalse []) (.jmp j [.var tmpVar])) ]
            none)
      , .mk cFalse.key
          (.case bVar
            [ .mk cTrue.key (.bind tmpVar (.ctor cFalse []) (.jmp j [.var tmpVar]))
            , .mk cFalse.key (.bind tmpVar (.ctor cTrue []) (.jmp j [.var tmpVar])) ]
            none) ]
      none)

theorem firEval_boolEq {P : Program} {k : Nat} {ρ : Env} {J : List IxCC.Fir.JEntry}
    {cFalse cTrue : CtorInfo} {j : IxCC.Fir.JoinId}
    {aVar bVar tmpVar outVar : IxCC.Fir.Var} {cont : Code} {a b : Bool}
    (hp : FirBoolPins P cFalse cTrue)
    (ha : ρ.get? aVar = some (firBoolVal cFalse cTrue a))
    (hb : ρ.get? bVar = some (firBoolVal cFalse cTrue b)) :
    IxCC.Fir.eval P k ρ J (firCodeBoolEq cFalse cTrue j aVar bVar tmpVar outVar cont) =
      IxCC.Fir.eval P k (ρ.insert outVar (firBoolVal cFalse cTrue (Ix.Kernel.boolEqFO a b))) J cont := by
  unfold firCodeBoolEq
  rw [firEval_jp_nonrec, firEval_case_bool hp ha]
  cases a with
  | true =>
    simp only [↓reduceIte]
    rw [firEval_case_bool hp hb]
    cases b with
    | true =>
      simp only [↓reduceIte, Ix.Kernel.boolEqFO]
      rw [firEval_bind_ctor (vs := []) rfl (by simp [hp.trueArity])]
      rw [firEval_jmp_head_nonrec (vs := [.ctor cTrue []])
            (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert_self]) rfl]
      rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Ix.Kernel.boolEqFO]
      rw [firEval_bind_ctor (vs := []) rfl (by simp [hp.falseArity])]
      rw [firEval_jmp_head_nonrec (vs := [.ctor cFalse []])
            (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert_self]) rfl]
      rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [firEval_case_bool hp hb]
    cases b with
    | true =>
      simp only [↓reduceIte, Ix.Kernel.boolEqFO]
      rw [firEval_bind_ctor (vs := []) rfl (by simp [hp.falseArity])]
      rw [firEval_jmp_head_nonrec (vs := [.ctor cFalse []])
            (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert_self]) rfl]
      rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Ix.Kernel.boolEqFO]
      rw [firEval_bind_ctor (vs := []) rfl (by simp [hp.trueArity])]
      rw [firEval_jmp_head_nonrec (vs := [.ctor cTrue []])
            (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert_self]) rfl]
      rfl

/-- Bind `outVar := firBoolVal cFalse cTrue (!a)` in 0 ticks. -/
def firCodeBoolNot (cFalse cTrue : CtorInfo) (j : IxCC.Fir.JoinId)
    (aVar tmpVar outVar : IxCC.Fir.Var) (cont : Code) : Code :=
  .jp j [outVar] false cont
    (.case aVar
      [ .mk cTrue.key (.bind tmpVar (.ctor cFalse []) (.jmp j [.var tmpVar]))
      , .mk cFalse.key (.bind tmpVar (.ctor cTrue []) (.jmp j [.var tmpVar])) ]
      none)

theorem firEval_boolNot {P : Program} {k : Nat} {ρ : Env} {J : List IxCC.Fir.JEntry}
    {cFalse cTrue : CtorInfo} {j : IxCC.Fir.JoinId}
    {aVar tmpVar outVar : IxCC.Fir.Var} {cont : Code} {a : Bool}
    (hp : FirBoolPins P cFalse cTrue)
    (ha : ρ.get? aVar = some (firBoolVal cFalse cTrue a)) :
    IxCC.Fir.eval P k ρ J (firCodeBoolNot cFalse cTrue j aVar tmpVar outVar cont) =
      IxCC.Fir.eval P k (ρ.insert outVar (firBoolVal cFalse cTrue (!a))) J cont := by
  unfold firCodeBoolNot
  rw [firEval_jp_nonrec, firEval_case_bool hp ha]
  cases a <;> simp only [↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false]
  · rw [firEval_bind_ctor (vs := []) rfl (by simp [hp.trueArity])]
    rw [firEval_jmp_head_nonrec (vs := [.ctor cTrue []])
          (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert_self]) rfl]
    rfl
  · rw [firEval_bind_ctor (vs := []) rfl (by simp [hp.falseArity])]
    rw [firEval_jmp_head_nonrec (vs := [.ctor cFalse []])
          (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert_self]) rfl]
    rfl

/-- Bind `outVar := firBoolVal cFalse cTrue (a && b)` in 0 ticks. -/
def firCodeBoolAnd (cFalse cTrue : CtorInfo) (j : IxCC.Fir.JoinId)
    (aVar bVar tmpVar outVar : IxCC.Fir.Var) (cont : Code) : Code :=
  .jp j [outVar] false cont
    (.case aVar
      [ .mk cTrue.key (.jmp j [.var bVar])
      , .mk cFalse.key (.bind tmpVar (.ctor cFalse []) (.jmp j [.var tmpVar])) ]
      none)

theorem firEval_boolAnd {P : Program} {k : Nat} {ρ : Env} {J : List IxCC.Fir.JEntry}
    {cFalse cTrue : CtorInfo} {j : IxCC.Fir.JoinId}
    {aVar bVar tmpVar outVar : IxCC.Fir.Var} {cont : Code} {a b : Bool}
    (hp : FirBoolPins P cFalse cTrue)
    (ha : ρ.get? aVar = some (firBoolVal cFalse cTrue a))
    (hb : ρ.get? bVar = some (firBoolVal cFalse cTrue b)) :
    IxCC.Fir.eval P k ρ J (firCodeBoolAnd cFalse cTrue j aVar bVar tmpVar outVar cont) =
      IxCC.Fir.eval P k (ρ.insert outVar (firBoolVal cFalse cTrue (a && b))) J cont := by
  unfold firCodeBoolAnd
  rw [firEval_jp_nonrec, firEval_case_bool hp ha]
  cases a with
  | true =>
    simp only [↓reduceIte, Bool.true_and]
    rw [firEval_jmp_head_nonrec (vs := [firBoolVal cFalse cTrue b])
          (by simp [IxCC.Fir.evalArgs, Arg.eval, hb]) rfl]
    rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
    rw [firEval_bind_ctor (vs := []) rfl (by simp [hp.falseArity])]
    rw [firEval_jmp_head_nonrec (vs := [.ctor cFalse []])
          (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert_self]) rfl]
    rfl

/-- Bind `outVar := if cond then valT else valF` (0 ticks). -/
def firCodeSelect (cFalse cTrue : CtorInfo) (j : IxCC.Fir.JoinId)
    (condVar outVar : IxCC.Fir.Var) (kTrue kFalse cont : Code) : Code :=
  .jp j [outVar] false cont
    (.case condVar [.mk cTrue.key kTrue, .mk cFalse.key kFalse] none)

/-- Return `firSignedNat cMk cFalse cTrue (SignedNat.norm neg mag)` in 0 ticks. -/
def firCodeReturnNormSignedNat (cMk cFalse cTrue : CtorInfo)
    (negVar magVar zVar tmpB tmpRes : IxCC.Fir.Var) : Code :=
  .bind zVar (.prim .natBeq [.var magVar, .lit (.nat 0)])
    (.case zVar
      [ .mk cTrue.key
          (.bind tmpB (.ctor cFalse [])
            (.bind tmpRes (.ctor cMk [.var tmpB, .lit (.nat 0)])
              (.ret (.var tmpRes))))
      , .mk cFalse.key
          (.bind tmpRes (.ctor cMk [.var negVar, .var magVar])
            (.ret (.var tmpRes))) ]
      none)

theorem firEval_returnNormSignedNat {P : Program} {k : Nat} {ρ : Env} {J : List IxCC.Fir.JEntry}
    {cMk cFalse cTrue : CtorInfo} {negVar magVar zVar tmpB tmpRes : Nat}
    {neg : Bool} {mag : Nat}
    (hp : FirBoolPins P cFalse cTrue) (hMkAr : cMk.arity = 2)
    (hneg : ρ.get? negVar = some (firBoolVal cFalse cTrue neg))
    (hmag : ρ.get? magVar = some (.lit (.nat mag)))
    (hneZN : zVar ≠ negVar) (hneZM : zVar ≠ magVar) :
    IxCC.Fir.eval P k ρ J (firCodeReturnNormSignedNat cMk cFalse cTrue negVar magVar zVar tmpB tmpRes) =
      .ok (firSignedNat cMk cFalse cTrue (Ix.Kernel.SignedNat.norm neg mag)) := by
  unfold firCodeReturnNormSignedNat Ix.Kernel.SignedNat.norm firSignedNat
  rw [firEval_bind_prim (evalRhs_natBeq hp (m := mag) (n := 0) (by simp [Arg.eval, hmag]) rfl)]
  rw [firEval_case_bool (b := Nat.beq mag 0) hp (by simp [IxCC.Src.NatMap.get?_insert_self])]
  cases hz : Nat.beq mag 0 with
  | true =>
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [firEval_bind_ctor (vs := []) rfl (by simp [hp.falseArity])]
    rw [firEval_bind_ctor (vs := [.ctor cFalse [], .lit (.nat 0)])
          (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert_self])
          (by simp [hMkAr])]
    exact firEval_ret_var (by simp [IxCC.Src.NatMap.get?_insert_self])
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hneg' : (ρ.insert zVar (firBoolVal cFalse cTrue false)).get? negVar =
        some (firBoolVal cFalse cTrue neg) := by
      rw [IxCC.Src.NatMap.get?_insert_ne _ _ hneZN.symm]; exact hneg
    have hmag' : (ρ.insert zVar (firBoolVal cFalse cTrue false)).get? magVar =
        some (.lit (.nat mag)) := by
      rw [IxCC.Src.NatMap.get?_insert_ne _ _ hneZM.symm]; exact hmag
    rw [firEval_bind_ctor (vs := [firBoolVal cFalse cTrue neg, .lit (.nat mag)])
          (by simp [IxCC.Fir.evalArgs, Arg.eval, hneg', hmag'])
          (by simp [hMkAr])]
    exact firEval_ret_var (by simp [IxCC.Src.NatMap.get?_insert_self, firBoolVal])

/-- Helper predicate tying a `SignedNatBigAdapter` to canonical `FirSignedNatVal` / `firSignedNat`. -/
def FirSignedNatAdapterMatches {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {rInt : BigRep}
    (iA : SignedNatBigAdapter (F := F) P cert plan world rInt)
    (cMk cFalse cTrue : CtorInfo) : Prop :=
  (∀ v a, iA.firSignedNat v a → FirSignedNatVal cMk.key cFalse.key cTrue.key v a) ∧
  (∀ a, iA.firOut a = firSignedNat cMk cFalse cTrue a)

/-! ### 2.6 `ixvm.prim.int_nat_abs` (`k = 1` tick) -/

/-- Canonical 0-call Fir body for `ixvm.prim.int_nat_abs a = a.mag` (param `[0]`). -/
def firCodeIntNatAbs (kMk : IxCC.Key.CtorKey) : Code :=
  .bind 1 (.proj 0 kMk 1) (.ret (.var 1))

theorem firRun_intNatAbs {P : Program} {g : FunId} {fd : Fun}
    {cMk cFalse cTrue : CtorInfo} {r0 : IxCC.Fir.Rep}
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0)])
    (hbody : fd.body = firCodeIntNatAbs cMk.key)
    {vA : Val} {a : Ix.Kernel.SignedNat}
    (hva : FirSignedNatVal cMk.key cFalse.key cTrue.key vA a) :
    IxCC.Fir.run P 1 g [vA] = .ok (.lit (.nat (Ix.Kernel.primIntNatAbs a))) := by
  obtain ⟨cMk', cB', hMkK, _, rfl⟩ := hva
  rw [firRun_unfold hfun (by simp [hparams]), hparams, hbody]
  dsimp only [List.map, IxCC.Fir.bindAll, firCodeIntNatAbs]
  rw [firEval_bind_proj2_1 (v0 := .ctor cB' []) (v1 := .lit (.nat a.mag))
        (by simp [IxCC.Src.NatMap.get?_insert_self]) hMkK]
  exact firEval_ret_var (by simp [IxCC.Src.NatMap.get?_insert_self]; rfl)

/-- **Zero-`hBody` Concrete `CertifiedBindingEntry` for `ixvm.prim.int_nat_abs` (`k = 1` tick).** -/
def concreteEntry_intNatAbs {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {fd : Fun} {aNm : String}
    {slope slack maxDepth : Nat} {rInt rOut : BigRep}
    {cMk cFalse cTrue : CtorInfo} {r0 : IxCC.Fir.Rep}
    (hSlack : 1 ≤ slack)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0)])
    (hbody : fd.body = firCodeIntNatAbs cMk.key)
    (fc : Gadgets.FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (iA : SignedNatBigAdapter (F := F) P cert plan s.world rInt)
    (hiA : FirSignedNatAdapterMatches iA cMk cFalse cTrue)
    (lOut : LimbsBigOutAdapter (F := F) P cert plan s.world rOut)
    (hwf : WorldHasFn s.world (qualified (funName g)) [aNm]
      (iA.unwrapWrap aNm (lOut.wrapExpr (.call "KernelPrim::int_nat_abs" (some []) [iA.argExpr aNm]))))
    (hParam : ∀ fd', P.fun? g = some fd' → paramBigReps cert plan (bigFast P cert) g fd' = [rInt])
    (hRet : retBigRep cert plan (bigFast P cert) g = rOut) :
    CertifiedBindingEntry P cert plan s slope slack maxDepth .primIntNatAbs :=
  CertifiedBindingEntry.ofIntNatAbs fc hchk iA lOut hwf hParam hRet
    fun vA a ha => ⟨1, hSlack, firRun_intNatAbs hfun hparams hbody (hiA.1 vA a ha)⟩

/-! ### 2.7 `ixvm.prim.int_neg` (`k = 1` tick) -/

/-- Canonical 0-call Fir body for `ixvm.prim.int_neg a = SignedNat.norm (!a.neg) a.mag` (param `[0]`). -/
def firCodeIntNeg (cMk cFalse cTrue : CtorInfo) : Code :=
  .bind 1 (.proj 0 cMk.key 0)
    (.bind 2 (.proj 0 cMk.key 1)
      (firCodeNormSign cFalse cTrue 0 1 2 3 4 5
        (firCodeBoolNot cFalse cTrue 1 5 6 7
          (firCodeReturnNormSignedNat cMk cFalse cTrue 7 2 8 9 10))))

theorem firRun_intNeg {P : Program} {g : FunId} {fd : Fun}
    {cMk cFalse cTrue : CtorInfo} {r0 : IxCC.Fir.Rep}
    (hp : FirBoolPins P cFalse cTrue) (hMkAr : cMk.arity = 2)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0)])
    (hbody : fd.body = firCodeIntNeg cMk cFalse cTrue)
    {vA : Val} {a : Ix.Kernel.SignedNat}
    (hva : FirSignedNatVal cMk.key cFalse.key cTrue.key vA a) :
    IxCC.Fir.run P 1 g [vA] = .ok (firSignedNat cMk cFalse cTrue (Ix.Kernel.primIntNeg a)) := by
  obtain ⟨cMk', cB', hMkK, hBK, rfl⟩ := hva
  rw [firRun_unfold hfun (by simp [hparams]), hparams, hbody]
  dsimp only [List.map, IxCC.Fir.bindAll, firCodeIntNeg]
  rw [firEval_bind_proj2_0 (v0 := .ctor cB' []) (v1 := .lit (.nat a.mag))
        (by simp [IxCC.Src.NatMap.get?_insert_self]) hMkK]
  rw [firEval_bind_proj2_1 (v0 := .ctor cB' []) (v1 := .lit (.nat a.mag))
        (by simp [IxCC.Src.NatMap.get?_insert]) hMkK]
  rw [firEval_normSign (mag := a.mag) hp (by simp [IxCC.Src.NatMap.get?_insert]) hBK
        (by simp [IxCC.Src.NatMap.get?_insert]) (by decide)]
  rw [firEval_boolNot (a := if Nat.beq a.mag 0 then false else a.neg) hp (by simp [IxCC.Src.NatMap.get?_insert])]
  rw [firEval_returnNormSignedNat (neg := !(if Nat.beq a.mag 0 then false else a.neg)) (mag := a.mag) hp hMkAr
        (by simp [IxCC.Src.NatMap.get?_insert])
        (by simp [IxCC.Src.NatMap.get?_insert]) (by decide) (by decide)]
  unfold Ix.Kernel.primIntNeg Ix.Kernel.SignedNat.norm
  cases Nat.beq a.mag 0 <;> rfl

/-- **Zero-`hBody` Concrete `CertifiedBindingEntry` for `ixvm.prim.int_neg` (`k = 1` tick).** -/
def concreteEntry_intNeg {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {fd : Fun} {aNm : String}
    {slope slack maxDepth : Nat} {rInt : BigRep}
    {cMk cFalse cTrue : CtorInfo} {r0 : IxCC.Fir.Rep}
    (hSlack : 1 ≤ slack)
    (hp : FirBoolPins P cFalse cTrue) (hMkAr : cMk.arity = 2)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0)])
    (hbody : fd.body = firCodeIntNeg cMk cFalse cTrue)
    (fc : Gadgets.FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (iA : SignedNatBigAdapter (F := F) P cert plan s.world rInt)
    (hiA : FirSignedNatAdapterMatches iA cMk cFalse cTrue)
    (hwf : WorldHasFn s.world (qualified (funName g)) [aNm]
      (iA.unwrapWrap aNm (iA.wrapResultExpr (.call "KernelPrim::int_neg" (some []) [iA.argExpr aNm]))))
    (hParam : ∀ fd', P.fun? g = some fd' → paramBigReps cert plan (bigFast P cert) g fd' = [rInt])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt) :
    CertifiedBindingEntry P cert plan s slope slack maxDepth .primIntNeg :=
  CertifiedBindingEntry.ofIntNeg fc hchk iA hwf hParam hRet
    fun vA a ha => ⟨1, hSlack, by rw [hiA.2]; exact firRun_intNeg hp hMkAr hfun hparams hbody (hiA.1 vA a ha)⟩

/-! ### 2.8 `ixvm.prim.int_mul` (`k = 1` tick) -/

/-- Canonical 0-call Fir body for `ixvm.prim.int_mul` (params `[0, 1]`). -/
def firCodeIntMul (cMk cFalse cTrue : CtorInfo) : Code :=
  .bind 2 (.proj 0 cMk.key 0)
    (.bind 3 (.proj 0 cMk.key 1)
      (.bind 4 (.proj 1 cMk.key 0)
        (.bind 5 (.proj 1 cMk.key 1)
          (firCodeNormSign cFalse cTrue 0 2 3 6 7 8
            (firCodeNormSign cFalse cTrue 1 4 5 9 10 11
              (firCodeBoolEq cFalse cTrue 2 8 11 12 13
                (firCodeBoolNot cFalse cTrue 3 13 14 15
                  (.bind 16 (.prim .natMul [.var 3, .var 5])
                    (firCodeReturnNormSignedNat cMk cFalse cTrue 15 16 17 18 19)))))))))

theorem firRun_intMul {P : Program} {g : FunId} {fd : Fun}
    {cMk cFalse cTrue : CtorInfo} {r0 r1 : IxCC.Fir.Rep}
    (hp : FirBoolPins P cFalse cTrue) (hMkAr : cMk.arity = 2)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : fd.body = firCodeIntMul cMk cFalse cTrue)
    {vA vB : Val} {a b : Ix.Kernel.SignedNat}
    (hva : FirSignedNatVal cMk.key cFalse.key cTrue.key vA a)
    (hvb : FirSignedNatVal cMk.key cFalse.key cTrue.key vB b) :
    IxCC.Fir.run P 1 g [vA, vB] = .ok (firSignedNat cMk cFalse cTrue (Ix.Kernel.primIntMul a b)) := by
  obtain ⟨cMkA, cBA, hMkA, hBA, rfl⟩ := hva
  obtain ⟨cMkB, cBB, hMkB, hBB, rfl⟩ := hvb
  rw [firRun_unfold hfun (by simp [hparams]), hparams, hbody]
  dsimp only [List.map, IxCC.Fir.bindAll, firCodeIntMul]
  rw [firEval_bind_proj2_0 (v0 := .ctor cBA []) (v1 := .lit (.nat a.mag))
        (by simp [IxCC.Src.NatMap.get?_insert]) hMkA]
  rw [firEval_bind_proj2_1 (v0 := .ctor cBA []) (v1 := .lit (.nat a.mag))
        (by simp [IxCC.Src.NatMap.get?_insert]) hMkA]
  rw [firEval_bind_proj2_0 (v0 := .ctor cBB []) (v1 := .lit (.nat b.mag))
        (by simp [IxCC.Src.NatMap.get?_insert]) hMkB]
  rw [firEval_bind_proj2_1 (v0 := .ctor cBB []) (v1 := .lit (.nat b.mag))
        (by simp [IxCC.Src.NatMap.get?_insert]) hMkB]
  rw [firEval_normSign (mag := a.mag) hp (by simp [IxCC.Src.NatMap.get?_insert]) hBA
        (by simp [IxCC.Src.NatMap.get?_insert]) (by decide)]
  rw [firEval_normSign (mag := b.mag) hp (by simp [IxCC.Src.NatMap.get?_insert]) hBB
        (by simp [IxCC.Src.NatMap.get?_insert]) (by decide)]
  rw [firEval_boolEq (a := if Nat.beq a.mag 0 then false else a.neg)
        (b := if Nat.beq b.mag 0 then false else b.neg) hp
        (by simp [IxCC.Src.NatMap.get?_insert]) (by simp [IxCC.Src.NatMap.get?_insert])]
  rw [firEval_boolNot (a := Ix.Kernel.boolEqFO (if Nat.beq a.mag 0 then false else a.neg)
        (if Nat.beq b.mag 0 then false else b.neg)) hp (by simp [IxCC.Src.NatMap.get?_insert])]
  rw [firEval_bind_prim (evalRhs_natMul (m := a.mag) (n := b.mag)
        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert])
        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]))]
  exact firEval_returnNormSignedNat
    (neg := !Ix.Kernel.boolEqFO (if Nat.beq a.mag 0 then false else a.neg)
      (if Nat.beq b.mag 0 then false else b.neg)) (mag := a.mag * b.mag) hp hMkAr
    (by simp [IxCC.Src.NatMap.get?_insert])
    (by simp [IxCC.Src.NatMap.get?_insert]) (by decide) (by decide)

/-- **Zero-`hBody` Concrete `CertifiedBindingEntry` for `ixvm.prim.int_mul` (`k = 1` tick).** -/
def concreteEntry_intMul {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {fd : Fun} {aNm bNm : String}
    {slope slack maxDepth : Nat} {rInt : BigRep}
    {cMk cFalse cTrue : CtorInfo} {r0 r1 : IxCC.Fir.Rep}
    (hSlack : 1 ≤ slack)
    (hp : FirBoolPins P cFalse cTrue) (hMkAr : cMk.arity = 2)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : fd.body = firCodeIntMul cMk cFalse cTrue)
    (fc : Gadgets.FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (iA : SignedNatBigAdapter (F := F) P cert plan s.world rInt)
    (hiA : FirSignedNatAdapterMatches iA cMk cFalse cTrue)
    (hab : aNm ≠ bNm) (hFreshB : bNm ∉ iA.boundNames aNm)
    (hDisjAB : ∀ x ∈ iA.boundNames aNm, x ∉ iA.boundNames bNm)
    (hFreshA : aNm ∉ iA.boundNames bNm)
    (hwf : WorldHasFn s.world (qualified (funName g)) [aNm, bNm]
      (iA.unwrapWrap aNm (iA.unwrapWrap bNm
        (iA.wrapResultExpr (.call "KernelPrim::int_mul" (some []) [iA.argExpr aNm, iA.argExpr bNm])))))
    (hParam : ∀ fd', P.fun? g = some fd' → paramBigReps cert plan (bigFast P cert) g fd' = [rInt, rInt])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt) :
    CertifiedBindingEntry P cert plan s slope slack maxDepth .primIntMul :=
  CertifiedBindingEntry.ofIntMul fc hchk iA hab hFreshB hDisjAB hFreshA hwf hParam hRet
    fun vA vB a b ha hb =>
      ⟨1, hSlack, by rw [hiA.2]; exact firRun_intMul hp hMkAr hfun hparams hbody (hiA.1 vA a ha) (hiA.1 vB b hb)⟩

/-! ### 2.9 `ixvm.prim.int_pow` (`k = 1` tick) -/

/-- Canonical 0-call Fir body for `ixvm.prim.int_pow a e` (params `[0, 1]`). -/
def firCodeIntPow (cMk cFalse cTrue : CtorInfo) : Code :=
  .bind 2 (.proj 0 cMk.key 0)
    (.bind 3 (.proj 0 cMk.key 1)
      (firCodeNormSign cFalse cTrue 0 2 3 4 5 6
        (.bind 7 (.prim .natMod [.var 1, .lit (.nat 2)])
          (.bind 8 (.prim .natBeq [.var 7, .lit (.nat 1)])
            (firCodeBoolAnd cFalse cTrue 1 6 8 9 10
              (.bind 11 (.prim .natPow [.var 3, .var 1])
                (firCodeReturnNormSignedNat cMk cFalse cTrue 10 11 12 13 14)))))))

theorem firRun_intPow {P : Program} {g : FunId} {fd : Fun}
    {cMk cFalse cTrue : CtorInfo} {r0 r1 : IxCC.Fir.Rep}
    (hp : FirBoolPins P cFalse cTrue) (hMkAr : cMk.arity = 2)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : fd.body = firCodeIntPow cMk cFalse cTrue)
    {vA : Val} {a : Ix.Kernel.SignedNat} (e : Nat)
    (hva : FirSignedNatVal cMk.key cFalse.key cTrue.key vA a) :
    IxCC.Fir.run P 1 g [vA, .lit (.nat e)] =
      .ok (firSignedNat cMk cFalse cTrue (Ix.Kernel.primIntPow a e)) := by
  obtain ⟨cMkA, cBA, hMkA, hBA, rfl⟩ := hva
  rw [firRun_unfold hfun (by simp [hparams]), hparams, hbody]
  dsimp only [List.map, IxCC.Fir.bindAll, firCodeIntPow]
  rw [firEval_bind_proj2_0 (v0 := .ctor cBA []) (v1 := .lit (.nat a.mag))
        (by simp [IxCC.Src.NatMap.get?_insert]) hMkA]
  rw [firEval_bind_proj2_1 (v0 := .ctor cBA []) (v1 := .lit (.nat a.mag))
        (by simp [IxCC.Src.NatMap.get?_insert]) hMkA]
  rw [firEval_normSign (mag := a.mag) hp (by simp [IxCC.Src.NatMap.get?_insert]) hBA
        (by simp [IxCC.Src.NatMap.get?_insert]) (by decide)]
  rw [firEval_bind_prim (evalRhs_natMod (m := e) (n := 2)
        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
  rw [firEval_bind_prim (evalRhs_natBeq hp (m := e % 2) (n := 1)
        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
  rw [firEval_boolAnd (a := if Nat.beq a.mag 0 then false else a.neg)
        (b := Nat.beq (e % 2) 1) hp
        (by simp [IxCC.Src.NatMap.get?_insert]) (by simp [IxCC.Src.NatMap.get?_insert])]
  rw [firEval_bind_prim (evalRhs_natPow (m := a.mag) (n := e)
        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert])
        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]))]
  exact firEval_returnNormSignedNat
    (neg := (if Nat.beq a.mag 0 then false else a.neg) && Nat.beq (e % 2) 1)
    (mag := a.mag ^ e) hp hMkAr
    (by simp [IxCC.Src.NatMap.get?_insert])
    (by simp [IxCC.Src.NatMap.get?_insert]) (by decide) (by decide)

/-- **Zero-`hBody` Concrete `CertifiedBindingEntry` for `ixvm.prim.int_pow` (`k = 1` tick).** -/
def concreteEntry_intPow {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {fd : Fun} {aNm eNm : String}
    {slope slack maxDepth : Nat} {rInt rLimb : BigRep}
    {cMk cFalse cTrue : CtorInfo} {r0 r1 : IxCC.Fir.Rep}
    (hSlack : 1 ≤ slack)
    (hp : FirBoolPins P cFalse cTrue) (hMkAr : cMk.arity = 2)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : fd.body = firCodeIntPow cMk cFalse cTrue)
    (fc : Gadgets.FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (iA : SignedNatBigAdapter (F := F) P cert plan s.world rInt)
    (hiA : FirSignedNatAdapterMatches iA cMk cFalse cTrue)
    (lIn : LimbsBigInAdapter (F := F) P cert plan s.world rLimb)
    (hae : aNm ≠ eNm) (hFreshE : eNm ∉ iA.boundNames aNm)
    (hwf : WorldHasFn s.world (qualified (funName g)) [aNm, eNm]
      (iA.unwrapWrap aNm (iA.wrapResultExpr (.call "KernelPrim::int_pow" (some []) [iA.argExpr aNm, lIn.unwrapExpr eNm]))))
    (hParam : ∀ fd', P.fun? g = some fd' → paramBigReps cert plan (bigFast P cert) g fd' = [rInt, rLimb])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt) :
    CertifiedBindingEntry P cert plan s slope slack maxDepth .primIntPow :=
  CertifiedBindingEntry.ofIntPow fc hchk iA lIn hae hFreshE hwf hParam hRet
    fun vA a e ha =>
      ⟨1, hSlack, by rw [hiA.2]; exact firRun_intPow hp hMkAr hfun hparams hbody e (hiA.1 vA a ha)⟩

/-! ### 2.10 `ixvm.prim.int_add` & `ixvm.prim.int_sub` (`k = 1` tick) -/

/-- Reusable 0-tick signed-addition body given normalized signs `saVar`, `sbVar` and magnitudes
`maVar`, `mbVar` (using fresh vars `20..26`). -/
def firCodeAddNormBody (cMk cFalse cTrue : CtorInfo) (jEq : IxCC.Fir.JoinId)
    (saVar maVar sbVar mbVar : IxCC.Fir.Var) : Code :=
  firCodeBoolEq cFalse cTrue jEq saVar sbVar 20 21
    (.case 21
      [ .mk cTrue.key
          (.bind 22 (.prim .natAdd [.var maVar, .var mbVar])
            (firCodeReturnNormSignedNat cMk cFalse cTrue saVar 22 23 24 25))
      , .mk cFalse.key
          (.bind 22 (.prim .natBle [.var maVar, .var mbVar])
            (.case 22
              [ .mk cTrue.key
                  (.bind 23 (.prim .natSub [.var mbVar, .var maVar])
                    (firCodeReturnNormSignedNat cMk cFalse cTrue sbVar 23 24 25 26))
              , .mk cFalse.key
                  (.bind 23 (.prim .natSub [.var maVar, .var mbVar])
                    (firCodeReturnNormSignedNat cMk cFalse cTrue saVar 23 24 25 26)) ]
              none)) ]
      none)

theorem firEval_addNormBody {P : Program} {k : Nat} {ρ : Env} {J : List IxCC.Fir.JEntry}
    {cMk cFalse cTrue : CtorInfo} {jEq : IxCC.Fir.JoinId}
    {saVar maVar sbVar mbVar : Nat} {sa sb : Bool} {ma mb : Nat}
    (hp : FirBoolPins P cFalse cTrue) (hMkAr : cMk.arity = 2)
    (hsa : ρ.get? saVar = some (firBoolVal cFalse cTrue sa))
    (hma : ρ.get? maVar = some (.lit (.nat ma)))
    (hsb : ρ.get? sbVar = some (firBoolVal cFalse cTrue sb))
    (hmb : ρ.get? mbVar = some (.lit (.nat mb)))
    (hLow : saVar < 20 ∧ maVar < 20 ∧ sbVar < 20 ∧ mbVar < 20) :
    IxCC.Fir.eval P k ρ J (firCodeAddNormBody cMk cFalse cTrue jEq saVar maVar sbVar mbVar) =
      .ok (firSignedNat cMk cFalse cTrue
        (if Ix.Kernel.boolEqFO sa sb then Ix.Kernel.SignedNat.norm sa (ma + mb)
         else if Nat.ble ma mb then Ix.Kernel.SignedNat.norm sb (mb - ma)
         else Ix.Kernel.SignedNat.norm sa (ma - mb))) := by
  obtain ⟨hsaLt, hmaLt, hsbLt, hmbLt⟩ := hLow
  unfold firCodeAddNormBody
  rw [firEval_boolEq hp hsa hsb]
  rw [firEval_case_bool (b := Ix.Kernel.boolEqFO sa sb) hp (by simp [IxCC.Src.NatMap.get?_insert_self])]
  have hma1 : (ρ.insert 21 (firBoolVal cFalse cTrue (Ix.Kernel.boolEqFO sa sb))).get? maVar =
      some (.lit (.nat ma)) := by
    rw [IxCC.Src.NatMap.get?_insert_ne (h := by omega)]; exact hma
  have hmb1 : (ρ.insert 21 (firBoolVal cFalse cTrue (Ix.Kernel.boolEqFO sa sb))).get? mbVar =
      some (.lit (.nat mb)) := by
    rw [IxCC.Src.NatMap.get?_insert_ne (h := by omega)]; exact hmb
  have hsa1 : (ρ.insert 21 (firBoolVal cFalse cTrue (Ix.Kernel.boolEqFO sa sb))).get? saVar =
      some (firBoolVal cFalse cTrue sa) := by
    rw [IxCC.Src.NatMap.get?_insert_ne (h := by omega)]; exact hsa
  have hsb1 : (ρ.insert 21 (firBoolVal cFalse cTrue (Ix.Kernel.boolEqFO sa sb))).get? sbVar =
      some (firBoolVal cFalse cTrue sb) := by
    rw [IxCC.Src.NatMap.get?_insert_ne (h := by omega)]; exact hsb
  cases heq : Ix.Kernel.boolEqFO sa sb with
  | true =>
    simp only [↓reduceIte]
    rw [heq] at hma1 hmb1 hsa1
    rw [firEval_bind_prim (evalRhs_natAdd (m := ma) (n := mb)
          (by simp [Arg.eval, hma1]) (by simp [Arg.eval, hmb1]))]
    exact firEval_returnNormSignedNat (neg := sa) (mag := ma + mb) hp hMkAr
      (by rw [IxCC.Src.NatMap.get?_insert_ne (h := by omega)]; exact hsa1)
      (by simp [IxCC.Src.NatMap.get?_insert_self]) (by omega) (by decide)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [heq] at hma1 hmb1 hsa1 hsb1
    rw [firEval_bind_prim (evalRhs_natBle hp (m := ma) (n := mb)
          (by simp [Arg.eval, hma1]) (by simp [Arg.eval, hmb1]))]
    rw [firEval_case_bool (b := Nat.ble ma mb) hp (by simp [IxCC.Src.NatMap.get?_insert_self])]
    cases hle : Nat.ble ma mb with
    | true =>
      simp only [↓reduceIte]
      rw [firEval_bind_prim (evalRhs_natSub (m := mb) (n := ma)
            (by simp only [Arg.eval]; rw [IxCC.Src.NatMap.get?_insert_ne (h := by omega)]; exact hmb1)
            (by simp only [Arg.eval]; rw [IxCC.Src.NatMap.get?_insert_ne (h := by omega)]; exact hma1))]
      exact firEval_returnNormSignedNat (neg := sb) (mag := mb - ma) hp hMkAr
        (by rw [IxCC.Src.NatMap.get?_insert_ne (h := by omega),
                IxCC.Src.NatMap.get?_insert_ne (h := by omega)]; exact hsb1)
        (by simp [IxCC.Src.NatMap.get?_insert_self]) (by omega) (by decide)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [firEval_bind_prim (evalRhs_natSub (m := ma) (n := mb)
            (by simp only [Arg.eval]; rw [IxCC.Src.NatMap.get?_insert_ne (h := by omega)]; exact hma1)
            (by simp only [Arg.eval]; rw [IxCC.Src.NatMap.get?_insert_ne (h := by omega)]; exact hmb1))]
      exact firEval_returnNormSignedNat (neg := sa) (mag := ma - mb) hp hMkAr
        (by rw [IxCC.Src.NatMap.get?_insert_ne (h := by omega),
                IxCC.Src.NatMap.get?_insert_ne (h := by omega)]; exact hsa1)
        (by simp [IxCC.Src.NatMap.get?_insert_self]) (by omega) (by decide)

/-- Canonical 0-call Fir body for `ixvm.prim.int_add` (params `[0, 1]`). -/
def firCodeIntAdd (cMk cFalse cTrue : CtorInfo) : Code :=
  .bind 2 (.proj 0 cMk.key 0)
    (.bind 3 (.proj 0 cMk.key 1)
      (.bind 4 (.proj 1 cMk.key 0)
        (.bind 5 (.proj 1 cMk.key 1)
          (firCodeNormSign cFalse cTrue 0 2 3 6 7 8
            (firCodeNormSign cFalse cTrue 1 4 5 9 10 11
              (firCodeAddNormBody cMk cFalse cTrue 2 8 3 11 5))))))

theorem firRun_intAdd {P : Program} {g : FunId} {fd : Fun}
    {cMk cFalse cTrue : CtorInfo} {r0 r1 : IxCC.Fir.Rep}
    (hp : FirBoolPins P cFalse cTrue) (hMkAr : cMk.arity = 2)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : fd.body = firCodeIntAdd cMk cFalse cTrue)
    {vA vB : Val} {a b : Ix.Kernel.SignedNat}
    (hva : FirSignedNatVal cMk.key cFalse.key cTrue.key vA a)
    (hvb : FirSignedNatVal cMk.key cFalse.key cTrue.key vB b) :
    IxCC.Fir.run P 1 g [vA, vB] = .ok (firSignedNat cMk cFalse cTrue (Ix.Kernel.primIntAdd a b)) := by
  obtain ⟨cMkA, cBA, hMkA, hBA, rfl⟩ := hva
  obtain ⟨cMkB, cBB, hMkB, hBB, rfl⟩ := hvb
  rw [firRun_unfold hfun (by simp [hparams]), hparams, hbody]
  dsimp only [List.map, IxCC.Fir.bindAll, firCodeIntAdd]
  rw [firEval_bind_proj2_0 (v0 := .ctor cBA []) (v1 := .lit (.nat a.mag))
        (by simp [IxCC.Src.NatMap.get?_insert]) hMkA]
  rw [firEval_bind_proj2_1 (v0 := .ctor cBA []) (v1 := .lit (.nat a.mag))
        (by simp [IxCC.Src.NatMap.get?_insert]) hMkA]
  rw [firEval_bind_proj2_0 (v0 := .ctor cBB []) (v1 := .lit (.nat b.mag))
        (by simp [IxCC.Src.NatMap.get?_insert]) hMkB]
  rw [firEval_bind_proj2_1 (v0 := .ctor cBB []) (v1 := .lit (.nat b.mag))
        (by simp [IxCC.Src.NatMap.get?_insert]) hMkB]
  rw [firEval_normSign (mag := a.mag) hp (by simp [IxCC.Src.NatMap.get?_insert]) hBA
        (by simp [IxCC.Src.NatMap.get?_insert]) (by decide)]
  rw [firEval_normSign (mag := b.mag) hp (by simp [IxCC.Src.NatMap.get?_insert]) hBB
        (by simp [IxCC.Src.NatMap.get?_insert]) (by decide)]
  exact firEval_addNormBody (sa := if Nat.beq a.mag 0 then false else a.neg)
    (ma := a.mag) (sb := if Nat.beq b.mag 0 then false else b.neg) (mb := b.mag) hp hMkAr
    (by simp [IxCC.Src.NatMap.get?_insert])
    (by simp [IxCC.Src.NatMap.get?_insert])
    (by simp [IxCC.Src.NatMap.get?_insert])
    (by simp [IxCC.Src.NatMap.get?_insert])
    (by decide)

/-- **Zero-`hBody` Concrete `CertifiedBindingEntry` for `ixvm.prim.int_add` (`k = 1` tick).** -/
def concreteEntry_intAdd {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {fd : Fun} {aNm bNm : String}
    {slope slack maxDepth : Nat} {rInt : BigRep}
    {cMk cFalse cTrue : CtorInfo} {r0 r1 : IxCC.Fir.Rep}
    (hSlack : 1 ≤ slack)
    (hp : FirBoolPins P cFalse cTrue) (hMkAr : cMk.arity = 2)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : fd.body = firCodeIntAdd cMk cFalse cTrue)
    (fc : Gadgets.FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (iA : SignedNatBigAdapter (F := F) P cert plan s.world rInt)
    (hiA : FirSignedNatAdapterMatches iA cMk cFalse cTrue)
    (hab : aNm ≠ bNm) (hFreshB : bNm ∉ iA.boundNames aNm)
    (hDisjAB : ∀ x ∈ iA.boundNames aNm, x ∉ iA.boundNames bNm)
    (hFreshA : aNm ∉ iA.boundNames bNm)
    (hwf : WorldHasFn s.world (qualified (funName g)) [aNm, bNm]
      (iA.unwrapWrap aNm (iA.unwrapWrap bNm
        (iA.wrapResultExpr (.call "KernelPrim::int_add" (some []) [iA.argExpr aNm, iA.argExpr bNm])))))
    (hParam : ∀ fd', P.fun? g = some fd' → paramBigReps cert plan (bigFast P cert) g fd' = [rInt, rInt])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt) :
    CertifiedBindingEntry P cert plan s slope slack maxDepth .primIntAdd :=
  CertifiedBindingEntry.ofIntAdd fc hchk iA hab hFreshB hDisjAB hFreshA hwf hParam hRet
    fun vA vB a b ha hb =>
      ⟨1, hSlack, by rw [hiA.2]; exact firRun_intAdd hp hMkAr hfun hparams hbody (hiA.1 vA a ha) (hiA.1 vB b hb)⟩

/-- Canonical 0-call Fir body for `ixvm.prim.int_sub` (params `[0, 1]`). -/
def firCodeIntSub (cMk cFalse cTrue : CtorInfo) : Code :=
  .bind 2 (.proj 0 cMk.key 0)
    (.bind 3 (.proj 0 cMk.key 1)
      (.bind 4 (.proj 1 cMk.key 0)
        (.bind 5 (.proj 1 cMk.key 1)
          (firCodeNormSign cFalse cTrue 0 2 3 6 7 8
            (firCodeNormSign cFalse cTrue 1 4 5 9 10 11
              (firCodeBoolNot cFalse cTrue 2 11 12 13
                (firCodeNormSign cFalse cTrue 3 13 5 14 15 16
                  (firCodeAddNormBody cMk cFalse cTrue 4 8 3 16 5))))))))

theorem firRun_intSub {P : Program} {g : FunId} {fd : Fun}
    {cMk cFalse cTrue : CtorInfo} {r0 r1 : IxCC.Fir.Rep}
    (hp : FirBoolPins P cFalse cTrue) (hMkAr : cMk.arity = 2)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : fd.body = firCodeIntSub cMk cFalse cTrue)
    {vA vB : Val} {a b : Ix.Kernel.SignedNat}
    (hva : FirSignedNatVal cMk.key cFalse.key cTrue.key vA a)
    (hvb : FirSignedNatVal cMk.key cFalse.key cTrue.key vB b) :
    IxCC.Fir.run P 1 g [vA, vB] = .ok (firSignedNat cMk cFalse cTrue (Ix.Kernel.primIntSub a b)) := by
  obtain ⟨cMkA, cBA, hMkA, hBA, rfl⟩ := hva
  obtain ⟨cMkB, cBB, hMkB, hBB, rfl⟩ := hvb
  rw [firRun_unfold hfun (by simp [hparams]), hparams, hbody]
  dsimp only [List.map, IxCC.Fir.bindAll, firCodeIntSub]
  rw [firEval_bind_proj2_0 (v0 := .ctor cBA []) (v1 := .lit (.nat a.mag))
        (by simp [IxCC.Src.NatMap.get?_insert]) hMkA]
  rw [firEval_bind_proj2_1 (v0 := .ctor cBA []) (v1 := .lit (.nat a.mag))
        (by simp [IxCC.Src.NatMap.get?_insert]) hMkA]
  rw [firEval_bind_proj2_0 (v0 := .ctor cBB []) (v1 := .lit (.nat b.mag))
        (by simp [IxCC.Src.NatMap.get?_insert]) hMkB]
  rw [firEval_bind_proj2_1 (v0 := .ctor cBB []) (v1 := .lit (.nat b.mag))
        (by simp [IxCC.Src.NatMap.get?_insert]) hMkB]
  rw [firEval_normSign (mag := a.mag) hp (by simp [IxCC.Src.NatMap.get?_insert]) hBA
        (by simp [IxCC.Src.NatMap.get?_insert]) (by decide)]
  rw [firEval_normSign (mag := b.mag) hp (by simp [IxCC.Src.NatMap.get?_insert]) hBB
        (by simp [IxCC.Src.NatMap.get?_insert]) (by decide)]
  rw [firEval_boolNot (a := if Nat.beq b.mag 0 then false else b.neg) hp (by simp [IxCC.Src.NatMap.get?_insert])]
  have h13 : ((((IxCC.Src.NatMap.leaf.insert 0 (Val.ctor cMkA [Val.ctor cBA [], Val.lit (.nat a.mag)])).insert 1
        (Val.ctor cMkB [Val.ctor cBB [], Val.lit (.nat b.mag)])).insert 2 (Val.ctor cBA [])).insert 3
        (Val.lit (.nat a.mag)) |>.insert 4 (Val.ctor cBB []) |>.insert 5 (Val.lit (.nat b.mag))
        |>.insert 8 (firBoolVal cFalse cTrue (if Nat.beq a.mag 0 then false else a.neg))
        |>.insert 11 (firBoolVal cFalse cTrue (if Nat.beq b.mag 0 then false else b.neg))
        |>.insert 13 (firBoolVal cFalse cTrue (!(if Nat.beq b.mag 0 then false else b.neg)))).get? 13 =
      some (.ctor (if !(if Nat.beq b.mag 0 then false else b.neg) then cTrue else cFalse) []) := by
    simp only [IxCC.Src.NatMap.get?_insert, ↓reduceIte, firBoolVal]
    cases !(if Nat.beq b.mag 0 then false else b.neg) <;> rfl
  have h13Key : (if !(if Nat.beq b.mag 0 then false else b.neg) then cTrue else cFalse).key =
      if !(if Nat.beq b.mag 0 then false else b.neg) then cTrue.key else cFalse.key := by
    cases !(if Nat.beq b.mag 0 then false else b.neg) <;> rfl
  rw [firEval_normSign (mag := b.mag) hp h13 h13Key (by simp [IxCC.Src.NatMap.get?_insert]) (by decide)]
  rw [firEval_addNormBody
        (sa := if Nat.beq a.mag 0 then false else a.neg) (ma := a.mag)
        (sb := if Nat.beq b.mag 0 then false else !(if Nat.beq b.mag 0 then false else b.neg))
        (mb := b.mag) hp hMkAr
        (by simp [IxCC.Src.NatMap.get?_insert])
        (by simp [IxCC.Src.NatMap.get?_insert])
        (by simp [IxCC.Src.NatMap.get?_insert])
        (by simp [IxCC.Src.NatMap.get?_insert])
        (by decide)]
  unfold Ix.Kernel.primIntSub Ix.Kernel.primIntAdd Ix.Kernel.primIntNeg Ix.Kernel.SignedNat.norm
  cases hb0 : Nat.beq b.mag 0 with
  | true =>
    have hbm : b.mag = 0 := Nat.eq_of_beq_eq_true hb0
    cases b with | mk bn bm =>
    dsimp only at hbm hb0 ⊢
    subst hbm
    simp
  | false =>
    simp [hb0]

/-- **Zero-`hBody` Concrete `CertifiedBindingEntry` for `ixvm.prim.int_sub` (`k = 1` tick).** -/
def concreteEntry_intSub {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {fd : Fun} {aNm bNm : String}
    {slope slack maxDepth : Nat} {rInt : BigRep}
    {cMk cFalse cTrue : CtorInfo} {r0 r1 : IxCC.Fir.Rep}
    (hSlack : 1 ≤ slack)
    (hp : FirBoolPins P cFalse cTrue) (hMkAr : cMk.arity = 2)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : fd.body = firCodeIntSub cMk cFalse cTrue)
    (fc : Gadgets.FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (iA : SignedNatBigAdapter (F := F) P cert plan s.world rInt)
    (hiA : FirSignedNatAdapterMatches iA cMk cFalse cTrue)
    (hab : aNm ≠ bNm) (hFreshB : bNm ∉ iA.boundNames aNm)
    (hDisjAB : ∀ x ∈ iA.boundNames aNm, x ∉ iA.boundNames bNm)
    (hFreshA : aNm ∉ iA.boundNames bNm)
    (hwf : WorldHasFn s.world (qualified (funName g)) [aNm, bNm]
      (iA.unwrapWrap aNm (iA.unwrapWrap bNm
        (iA.wrapResultExpr (.call "KernelPrim::int_sub" (some []) [iA.argExpr aNm, iA.argExpr bNm])))))
    (hParam : ∀ fd', P.fun? g = some fd' → paramBigReps cert plan (bigFast P cert) g fd' = [rInt, rInt])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt) :
    CertifiedBindingEntry P cert plan s slope slack maxDepth .primIntSub :=
  CertifiedBindingEntry.ofIntSub fc hchk iA hab hFreshB hDisjAB hFreshA hwf hParam hRet
    fun vA vB a b ha hb =>
      ⟨1, hSlack, by rw [hiA.2]; exact firRun_intSub hp hMkAr hfun hparams hbody (hiA.1 vA a ha) (hiA.1 vB b hb)⟩

/-! ### 2.11 `ixvm.prim.int_ediv` & `ixvm.prim.int_emod` (`k = 1` tick) -/

/-- Canonical 0-call Fir body for `ixvm.prim.int_ediv` (params `[0, 1]`). -/
def firCodeIntEdiv (cMk cFalse cTrue : CtorInfo) : Code :=
  .bind 2 (.proj 0 cMk.key 0)
    (.bind 3 (.proj 0 cMk.key 1)
      (.bind 4 (.proj 1 cMk.key 0)
        (.bind 5 (.proj 1 cMk.key 1)
          (.bind 6 (.prim .natBeq [.var 5, .lit (.nat 0)])
            (.case 6
              [ .mk cTrue.key
                  (.bind 7 (.ctor cFalse [])
                    (.bind 8 (.ctor cMk [.var 7, .lit (.nat 0)])
                      (.ret (.var 8))))
              , .mk cFalse.key
                  (firCodeNormSign cFalse cTrue 0 2 3 7 8 9
                    (firCodeNormSign cFalse cTrue 1 4 5 10 11 12
                      (.bind 13 (.prim .natMod [.var 3, .var 5])
                        (.bind 14 (.prim .natBeq [.var 13, .lit (.nat 0)])
                          (firCodeBoolNot cFalse cTrue 2 14 15 16
                            (firCodeBoolAnd cFalse cTrue 3 9 16 17 18
                              (.bind 19 (.prim .natDiv [.var 3, .var 5])
                                (firCodeBoolEq cFalse cTrue 4 9 12 20 21
                                  (firCodeBoolNot cFalse cTrue 5 21 22 23
                                    (.case 18
                                      [ .mk cTrue.key
                                          (.bind 24 (.prim .natAdd [.var 19, .lit (.nat 1)])
                                            (firCodeReturnNormSignedNat cMk cFalse cTrue 23 24 25 26 27))
                                      , .mk cFalse.key
                                          (firCodeReturnNormSignedNat cMk cFalse cTrue 23 19 25 26 27) ]
                                      none)))))))))) ]
              none)))))

theorem firRun_intEdiv {P : Program} {g : FunId} {fd : Fun}
    {cMk cFalse cTrue : CtorInfo} {r0 r1 : IxCC.Fir.Rep}
    (hp : FirBoolPins P cFalse cTrue) (hMkAr : cMk.arity = 2)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : fd.body = firCodeIntEdiv cMk cFalse cTrue)
    {vA vB : Val} {a b : Ix.Kernel.SignedNat}
    (hva : FirSignedNatVal cMk.key cFalse.key cTrue.key vA a)
    (hvb : FirSignedNatVal cMk.key cFalse.key cTrue.key vB b) :
    IxCC.Fir.run P 1 g [vA, vB] = .ok (firSignedNat cMk cFalse cTrue (Ix.Kernel.primIntEdiv a b)) := by
  obtain ⟨cMkA, cBA, hMkA, hBA, rfl⟩ := hva
  obtain ⟨cMkB, cBB, hMkB, hBB, rfl⟩ := hvb
  rw [firRun_unfold hfun (by simp [hparams]), hparams, hbody]
  dsimp only [List.map, IxCC.Fir.bindAll, firCodeIntEdiv]
  rw [firEval_bind_proj2_0 (v0 := .ctor cBA []) (v1 := .lit (.nat a.mag))
        (by simp [IxCC.Src.NatMap.get?_insert]) hMkA]
  rw [firEval_bind_proj2_1 (v0 := .ctor cBA []) (v1 := .lit (.nat a.mag))
        (by simp [IxCC.Src.NatMap.get?_insert]) hMkA]
  rw [firEval_bind_proj2_0 (v0 := .ctor cBB []) (v1 := .lit (.nat b.mag))
        (by simp [IxCC.Src.NatMap.get?_insert]) hMkB]
  rw [firEval_bind_proj2_1 (v0 := .ctor cBB []) (v1 := .lit (.nat b.mag))
        (by simp [IxCC.Src.NatMap.get?_insert]) hMkB]
  rw [firEval_bind_prim (evalRhs_natBeq hp (m := b.mag) (n := 0)
        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
  rw [firEval_case_bool (b := Nat.beq b.mag 0) hp (by simp [IxCC.Src.NatMap.get?_insert_self])]
  unfold Ix.Kernel.primIntEdiv
  cases hb0 : Nat.beq b.mag 0 with
  | true =>
    simp only [↓reduceIte]
    rw [firEval_bind_ctor (vs := []) rfl (by simp [hp.falseArity])]
    rw [firEval_bind_ctor (vs := [.ctor cFalse [], .lit (.nat 0)])
          (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert])
          (by simp [hMkAr])]
    exact firEval_ret_var (by simp [IxCC.Src.NatMap.get?_insert_self]; rfl)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [firEval_normSign (mag := a.mag) hp (by simp [IxCC.Src.NatMap.get?_insert]) hBA
          (by simp [IxCC.Src.NatMap.get?_insert]) (by decide)]
    rw [firEval_normSign (mag := b.mag) hp (by simp [IxCC.Src.NatMap.get?_insert]) hBB
          (by simp [IxCC.Src.NatMap.get?_insert]) (by decide)]
    rw [firEval_bind_prim (evalRhs_natMod (m := a.mag) (n := b.mag)
          (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert])
          (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]))]
    rw [firEval_bind_prim (evalRhs_natBeq hp (m := a.mag % b.mag) (n := 0)
          (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
    rw [firEval_boolNot (a := Nat.beq (a.mag % b.mag) 0) hp (by simp [IxCC.Src.NatMap.get?_insert])]
    rw [firEval_boolAnd (a := if Nat.beq a.mag 0 then false else a.neg)
          (b := !Nat.beq (a.mag % b.mag) 0) hp
          (by simp [IxCC.Src.NatMap.get?_insert]) (by simp [IxCC.Src.NatMap.get?_insert])]
    rw [firEval_bind_prim (evalRhs_natDiv (m := a.mag) (n := b.mag)
          (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert])
          (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]))]
    rw [firEval_boolEq (a := if Nat.beq a.mag 0 then false else a.neg)
          (b := if Nat.beq b.mag 0 then false else b.neg) hp
          (by simp [IxCC.Src.NatMap.get?_insert]) (by simp [IxCC.Src.NatMap.get?_insert])]
    rw [firEval_boolNot (a := Ix.Kernel.boolEqFO (if Nat.beq a.mag 0 then false else a.neg)
          (if Nat.beq b.mag 0 then false else b.neg)) hp (by simp [IxCC.Src.NatMap.get?_insert])]
    rw [firEval_case_bool (b := ((if Nat.beq a.mag 0 then false else a.neg) && !Nat.beq (a.mag % b.mag) 0))
          hp (by simp [IxCC.Src.NatMap.get?_insert])]
    cases hcond : ((if Nat.beq a.mag 0 then false else a.neg) && !Nat.beq (a.mag % b.mag) 0) with
    | true =>
      simp only [↓reduceIte, hb0, Bool.false_eq_true]
      rw [firEval_bind_prim (evalRhs_natAdd (m := a.mag / b.mag) (n := 1)
            (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
      exact firEval_returnNormSignedNat
        (neg := !Ix.Kernel.boolEqFO (if Nat.beq a.mag 0 then false else a.neg) b.neg)
        (mag := a.mag / b.mag + 1) hp hMkAr
        (by simp [IxCC.Src.NatMap.get?_insert])
        (by simp [IxCC.Src.NatMap.get?_insert]) (by decide) (by decide)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, hb0]
      exact firEval_returnNormSignedNat
        (neg := !Ix.Kernel.boolEqFO (if Nat.beq a.mag 0 then false else a.neg) b.neg)
        (mag := a.mag / b.mag) hp hMkAr
        (by simp [IxCC.Src.NatMap.get?_insert])
        (by simp [IxCC.Src.NatMap.get?_insert]) (by decide) (by decide)

/-- **Zero-`hBody` Concrete `CertifiedBindingEntry` for `ixvm.prim.int_ediv` (`k = 1` tick).** -/
def concreteEntry_intEdiv {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {fd : Fun} {aNm bNm : String}
    {slope slack maxDepth : Nat} {rInt : BigRep}
    {cMk cFalse cTrue : CtorInfo} {r0 r1 : IxCC.Fir.Rep}
    (hSlack : 1 ≤ slack)
    (hp : FirBoolPins P cFalse cTrue) (hMkAr : cMk.arity = 2)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : fd.body = firCodeIntEdiv cMk cFalse cTrue)
    (fc : Gadgets.FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (iA : SignedNatBigAdapter (F := F) P cert plan s.world rInt)
    (hiA : FirSignedNatAdapterMatches iA cMk cFalse cTrue)
    (hab : aNm ≠ bNm) (hFreshB : bNm ∉ iA.boundNames aNm)
    (hDisjAB : ∀ x ∈ iA.boundNames aNm, x ∉ iA.boundNames bNm)
    (hFreshA : aNm ∉ iA.boundNames bNm)
    (hwf : WorldHasFn s.world (qualified (funName g)) [aNm, bNm]
      (iA.unwrapWrap aNm (iA.unwrapWrap bNm
        (iA.wrapResultExpr (.call "KernelPrim::int_ediv" (some []) [iA.argExpr aNm, iA.argExpr bNm])))))
    (hParam : ∀ fd', P.fun? g = some fd' → paramBigReps cert plan (bigFast P cert) g fd' = [rInt, rInt])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt) :
    CertifiedBindingEntry P cert plan s slope slack maxDepth .primIntEdiv :=
  CertifiedBindingEntry.ofIntEdiv fc hchk iA hab hFreshB hDisjAB hFreshA hwf hParam hRet
    fun vA vB a b ha hb =>
      ⟨1, hSlack, by rw [hiA.2]; exact firRun_intEdiv hp hMkAr hfun hparams hbody (hiA.1 vA a ha) (hiA.1 vB b hb)⟩

/-- Canonical 0-call Fir body for `ixvm.prim.int_emod` (params `[0, 1]`). -/
def firCodeIntEmod (cMk cFalse cTrue : CtorInfo) : Code :=
  .bind 2 (.proj 0 cMk.key 0)
    (.bind 3 (.proj 0 cMk.key 1)
      (.bind 4 (.proj 1 cMk.key 1)
        (firCodeNormSign cFalse cTrue 0 2 3 5 6 7
          (.bind 8 (.prim .natBeq [.var 4, .lit (.nat 0)])
            (.case 8
              [ .mk cTrue.key (firCodeReturnNormSignedNat cMk cFalse cTrue 7 3 9 10 11)
              , .mk cFalse.key
                  (.bind 9 (.prim .natMod [.var 3, .var 4])
                    (.bind 10 (.prim .natBeq [.var 9, .lit (.nat 0)])
                      (firCodeBoolNot cFalse cTrue 1 10 11 12
                        (firCodeBoolAnd cFalse cTrue 2 7 12 13 14
                          (.case 14
                            [ .mk cTrue.key
                                (.bind 15 (.prim .natSub [.var 4, .var 9])
                                  (.bind 16 (.ctor cFalse [])
                                    (.bind 17 (.ctor cMk [.var 16, .var 15])
                                      (.ret (.var 17)))))
                            , .mk cFalse.key
                                (.bind 16 (.ctor cFalse [])
                                  (.bind 17 (.ctor cMk [.var 16, .var 9])
                                    (.ret (.var 17)))) ]
                            none))))) ]
              none)))))

theorem firRun_intEmod {P : Program} {g : FunId} {fd : Fun}
    {cMk cFalse cTrue : CtorInfo} {r0 r1 : IxCC.Fir.Rep}
    (hp : FirBoolPins P cFalse cTrue) (hMkAr : cMk.arity = 2)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : fd.body = firCodeIntEmod cMk cFalse cTrue)
    {vA vB : Val} {a b : Ix.Kernel.SignedNat}
    (hva : FirSignedNatVal cMk.key cFalse.key cTrue.key vA a)
    (hvb : FirSignedNatVal cMk.key cFalse.key cTrue.key vB b) :
    IxCC.Fir.run P 1 g [vA, vB] = .ok (firSignedNat cMk cFalse cTrue (Ix.Kernel.primIntEmod a b)) := by
  obtain ⟨cMkA, cBA, hMkA, hBA, rfl⟩ := hva
  obtain ⟨cMkB, cBB, hMkB, _, rfl⟩ := hvb
  rw [firRun_unfold hfun (by simp [hparams]), hparams, hbody]
  dsimp only [List.map, IxCC.Fir.bindAll, firCodeIntEmod]
  rw [firEval_bind_proj2_0 (v0 := .ctor cBA []) (v1 := .lit (.nat a.mag))
        (by simp [IxCC.Src.NatMap.get?_insert]) hMkA]
  rw [firEval_bind_proj2_1 (v0 := .ctor cBA []) (v1 := .lit (.nat a.mag))
        (by simp [IxCC.Src.NatMap.get?_insert]) hMkA]
  rw [firEval_bind_proj2_1 (v0 := .ctor cBB []) (v1 := .lit (.nat b.mag))
        (by simp [IxCC.Src.NatMap.get?_insert]) hMkB]
  rw [firEval_normSign (mag := a.mag) hp (by simp [IxCC.Src.NatMap.get?_insert]) hBA
        (by simp [IxCC.Src.NatMap.get?_insert]) (by decide)]
  rw [firEval_bind_prim (evalRhs_natBeq hp (m := b.mag) (n := 0)
        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
  rw [firEval_case_bool (b := Nat.beq b.mag 0) hp (by simp [IxCC.Src.NatMap.get?_insert_self])]
  unfold Ix.Kernel.primIntEmod
  cases hb0 : Nat.beq b.mag 0 with
  | true =>
    simp only [↓reduceIte]
    rw [firEval_returnNormSignedNat (neg := if Nat.beq a.mag 0 then false else a.neg) (mag := a.mag)
          hp hMkAr (by simp [IxCC.Src.NatMap.get?_insert]) (by simp [IxCC.Src.NatMap.get?_insert])
          (by decide) (by decide)]
    unfold Ix.Kernel.SignedNat.norm
    cases Nat.beq a.mag 0 <;> rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [firEval_bind_prim (evalRhs_natMod (m := a.mag) (n := b.mag)
          (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert])
          (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]))]
    rw [firEval_bind_prim (evalRhs_natBeq hp (m := a.mag % b.mag) (n := 0)
          (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
    rw [firEval_boolNot (a := Nat.beq (a.mag % b.mag) 0) hp (by simp [IxCC.Src.NatMap.get?_insert])]
    rw [firEval_boolAnd (a := if Nat.beq a.mag 0 then false else a.neg)
          (b := !Nat.beq (a.mag % b.mag) 0) hp
          (by simp [IxCC.Src.NatMap.get?_insert]) (by simp [IxCC.Src.NatMap.get?_insert])]
    rw [firEval_case_bool (b := ((if Nat.beq a.mag 0 then false else a.neg) && !Nat.beq (a.mag % b.mag) 0))
          hp (by simp [IxCC.Src.NatMap.get?_insert_self])]
    cases hcond : ((if Nat.beq a.mag 0 then false else a.neg) && !Nat.beq (a.mag % b.mag) 0) with
    | true =>
      simp only [↓reduceIte]
      rw [firEval_bind_prim (evalRhs_natSub (m := b.mag) (n := a.mag % b.mag)
            (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert])
            (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]))]
      rw [firEval_bind_ctor (vs := []) rfl (by simp [hp.falseArity])]
      rw [firEval_bind_ctor (vs := [.ctor cFalse [], .lit (.nat (b.mag - a.mag % b.mag))])
            (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert])
            (by simp [hMkAr])]
      exact firEval_ret_var (by simp [IxCC.Src.NatMap.get?_insert_self]; rfl)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [firEval_bind_ctor (vs := []) rfl (by simp [hp.falseArity])]
      rw [firEval_bind_ctor (vs := [.ctor cFalse [], .lit (.nat (a.mag % b.mag))])
            (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert])
            (by simp [hMkAr])]
      exact firEval_ret_var (by simp [IxCC.Src.NatMap.get?_insert_self]; rfl)

/-- **Zero-`hBody` Concrete `CertifiedBindingEntry` for `ixvm.prim.int_emod` (`k = 1` tick).** -/
def concreteEntry_intEmod {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {fd : Fun} {aNm bNm : String}
    {slope slack maxDepth : Nat} {rInt : BigRep}
    {cMk cFalse cTrue : CtorInfo} {r0 r1 : IxCC.Fir.Rep}
    (hSlack : 1 ≤ slack)
    (hp : FirBoolPins P cFalse cTrue) (hMkAr : cMk.arity = 2)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : fd.body = firCodeIntEmod cMk cFalse cTrue)
    (fc : Gadgets.FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (iA : SignedNatBigAdapter (F := F) P cert plan s.world rInt)
    (hiA : FirSignedNatAdapterMatches iA cMk cFalse cTrue)
    (hab : aNm ≠ bNm) (hFreshB : bNm ∉ iA.boundNames aNm)
    (hDisjAB : ∀ x ∈ iA.boundNames aNm, x ∉ iA.boundNames bNm)
    (hFreshA : aNm ∉ iA.boundNames bNm)
    (hwf : WorldHasFn s.world (qualified (funName g)) [aNm, bNm]
      (iA.unwrapWrap aNm (iA.unwrapWrap bNm
        (iA.wrapResultExpr (.call "KernelPrim::int_emod" (some []) [iA.argExpr aNm, iA.argExpr bNm])))))
    (hParam : ∀ fd', P.fun? g = some fd' → paramBigReps cert plan (bigFast P cert) g fd' = [rInt, rInt])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt) :
    CertifiedBindingEntry P cert plan s slope slack maxDepth .primIntEmod :=
  CertifiedBindingEntry.ofIntEmod fc hchk iA hab hFreshB hDisjAB hFreshA hwf hParam hRet
    fun vA vB a b ha hb =>
      ⟨1, hSlack, by rw [hiA.2]; exact firRun_intEmod hp hMkAr hfun hparams hbody (hiA.1 vA a ha) (hiA.1 vB b hb)⟩

/-! ### 2.12 `ixvm.prim.int_bmod` & `ixvm.prim.int_bdiv` (`k = 1` tick) -/

/-- Canonical 0-call Fir body for `ixvm.prim.int_bmod a m` (params `[0, 1]`). -/
def firCodeIntBmod (cMk cFalse cTrue : CtorInfo) : Code :=
  .bind 2 (.proj 0 cMk.key 0)
    (.bind 3 (.proj 0 cMk.key 1)
      (firCodeNormSign cFalse cTrue 0 2 3 4 5 6
        (.bind 7 (.prim .natBeq [.var 1, .lit (.nat 0)])
          (.case 7
            [ .mk cTrue.key (firCodeReturnNormSignedNat cMk cFalse cTrue 6 3 8 9 10)
            , .mk cFalse.key
                (.bind 8 (.prim .natMod [.var 3, .var 1])
                  (.bind 9 (.prim .natBeq [.var 8, .lit (.nat 0)])
                    (firCodeBoolNot cFalse cTrue 1 9 10 11
                      (firCodeBoolAnd cFalse cTrue 2 6 11 12 13
                        (.jp 3 [14] false
                          (.bind 15 (.prim .natAdd [.var 1, .lit (.nat 1)])
                            (.bind 16 (.prim .natDiv [.var 15, .lit (.nat 2)])
                              (.bind 17 (.prim .natBle [.var 16, .var 14])
                                (.case 17
                                  [ .mk cTrue.key
                                      (.bind 18 (.prim .natSub [.var 1, .var 14])
                                        (.bind 19 (.ctor cTrue [])
                                          (firCodeReturnNormSignedNat cMk cFalse cTrue 19 18 20 21 22)))
                                  , .mk cFalse.key
                                      (.bind 18 (.ctor cFalse [])
                                        (.bind 19 (.ctor cMk [.var 18, .var 14])
                                          (.ret (.var 19)))) ]
                                  none))))
                          (.case 13
                            [ .mk cTrue.key
                                (.bind 23 (.prim .natSub [.var 1, .var 8])
                                  (.jmp 3 [.var 23]))
                            , .mk cFalse.key (.jmp 3 [.var 8]) ]
                            none)))))) ]
            none))))

theorem firRun_intBmod {P : Program} {g : FunId} {fd : Fun}
    {cMk cFalse cTrue : CtorInfo} {r0 r1 : IxCC.Fir.Rep}
    (hp : FirBoolPins P cFalse cTrue) (hMkAr : cMk.arity = 2)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : fd.body = firCodeIntBmod cMk cFalse cTrue)
    {vA : Val} {a : Ix.Kernel.SignedNat} (m : Nat)
    (hva : FirSignedNatVal cMk.key cFalse.key cTrue.key vA a) :
    IxCC.Fir.run P 1 g [vA, .lit (.nat m)] =
      .ok (firSignedNat cMk cFalse cTrue (Ix.Kernel.primIntBmod a m)) := by
  obtain ⟨cMkA, cBA, hMkA, hBA, rfl⟩ := hva
  rw [firRun_unfold hfun (by simp [hparams]), hparams, hbody]
  dsimp only [List.map, IxCC.Fir.bindAll, firCodeIntBmod]
  rw [firEval_bind_proj2_0 (v0 := .ctor cBA []) (v1 := .lit (.nat a.mag))
        (by simp [IxCC.Src.NatMap.get?_insert]) hMkA]
  rw [firEval_bind_proj2_1 (v0 := .ctor cBA []) (v1 := .lit (.nat a.mag))
        (by simp [IxCC.Src.NatMap.get?_insert]) hMkA]
  rw [firEval_normSign (mag := a.mag) hp (by simp [IxCC.Src.NatMap.get?_insert]) hBA
        (by simp [IxCC.Src.NatMap.get?_insert]) (by decide)]
  rw [firEval_bind_prim (evalRhs_natBeq hp (m := m) (n := 0)
        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
  rw [firEval_case_bool (b := Nat.beq m 0) hp (by simp [IxCC.Src.NatMap.get?_insert_self])]
  unfold Ix.Kernel.primIntBmod
  cases hm0 : Nat.beq m 0 with
  | true =>
    simp only [↓reduceIte]
    rw [firEval_returnNormSignedNat (neg := if Nat.beq a.mag 0 then false else a.neg) (mag := a.mag)
          hp hMkAr (by simp [IxCC.Src.NatMap.get?_insert]) (by simp [IxCC.Src.NatMap.get?_insert])
          (by decide) (by decide)]
    unfold Ix.Kernel.SignedNat.norm
    cases Nat.beq a.mag 0 <;> rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [firEval_bind_prim (evalRhs_natMod (m := a.mag) (n := m)
          (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert])
          (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]))]
    rw [firEval_bind_prim (evalRhs_natBeq hp (m := a.mag % m) (n := 0)
          (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
    rw [firEval_boolNot (a := Nat.beq (a.mag % m) 0) hp (by simp [IxCC.Src.NatMap.get?_insert])]
    rw [firEval_boolAnd (a := if Nat.beq a.mag 0 then false else a.neg)
          (b := !Nat.beq (a.mag % m) 0) hp
          (by simp [IxCC.Src.NatMap.get?_insert]) (by simp [IxCC.Src.NatMap.get?_insert])]
    rw [firEval_jp_nonrec]
    rw [firEval_case_bool (b := ((if Nat.beq a.mag 0 then false else a.neg) && !Nat.beq (a.mag % m) 0))
          hp (by simp [IxCC.Src.NatMap.get?_insert_self])]
    set rVal : Nat :=
      if ((if Nat.beq a.mag 0 then false else a.neg) && !Nat.beq (a.mag % m) 0) = true
      then m - a.mag % m else a.mag % m
    have hstep :
        ∀ (ρMid : Env) (cont : Code),
          ρMid.get? 1 = some (.lit (.nat m)) →
          ρMid.get? 8 = some (.lit (.nat (a.mag % m))) →
          IxCC.Fir.eval P 0 ρMid
            [{ id := 3, charged := false, env := ρMid, params := [14], body := cont, isRec := false }]
            (if ((if Nat.beq a.mag 0 then false else a.neg) && !Nat.beq (a.mag % m) 0) = true then
              .bind 23 (.prim .natSub [.var 1, .var 8]) (.jmp 3 [.var 23])
             else .jmp 3 [.var 8]) =
          IxCC.Fir.eval P 0 (ρMid.insert 14 (.lit (.nat rVal))) [] cont := by
      intro ρMid cont h1 h8
      cases hcond : ((if Nat.beq a.mag 0 then false else a.neg) && !Nat.beq (a.mag % m) 0) with
      | true =>
        simp only [↓reduceIte]
        rw [firEval_bind_prim (evalRhs_natSub (m := m) (n := a.mag % m)
              (by simp [Arg.eval, h1]) (by simp [Arg.eval, h8]))]
        rw [firEval_jmp_head_nonrec (vs := [.lit (.nat (m - a.mag % m))])
              (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl]
        simp only [IxCC.Fir.bindAll, rVal, hcond, ↓reduceIte]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [firEval_jmp_head_nonrec (vs := [.lit (.nat (a.mag % m))])
              (by simp [IxCC.Fir.evalArgs, Arg.eval, h8]) rfl]
        simp only [IxCC.Fir.bindAll, rVal, hcond, Bool.false_eq_true, ↓reduceIte]
    rw [hstep _ _ (by simp [IxCC.Src.NatMap.get?_insert]) (by simp [IxCC.Src.NatMap.get?_insert])]
    rw [firEval_bind_prim (evalRhs_natAdd (m := m) (n := 1)
          (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
    rw [firEval_bind_prim (evalRhs_natDiv (m := m + 1) (n := 2)
          (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
    rw [firEval_bind_prim (evalRhs_natBle hp (m := (m + 1) / 2) (n := rVal)
          (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert])
          (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]))]
    rw [firEval_case_bool (b := Nat.ble ((m + 1) / 2) rVal) hp (by simp [IxCC.Src.NatMap.get?_insert_self])]
    cases hhalf : Nat.ble ((m + 1) / 2) rVal with
    | true =>
      simp only [↓reduceIte]
      rw [firEval_bind_prim (evalRhs_natSub (m := m) (n := rVal)
            (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert])
            (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]))]
      rw [firEval_bind_ctor (vs := []) rfl (by simp [hp.trueArity])]
      exact firEval_returnNormSignedNat (neg := true) (mag := m - rVal) hp hMkAr
        (by simp [IxCC.Src.NatMap.get?_insert, firBoolVal])
        (by simp [IxCC.Src.NatMap.get?_insert]) (by decide) (by decide)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [firEval_bind_ctor (vs := []) rfl (by simp [hp.falseArity])]
      rw [firEval_bind_ctor (vs := [.ctor cFalse [], .lit (.nat rVal)])
            (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert])
            (by simp [hMkAr])]
      exact firEval_ret_var (by simp [IxCC.Src.NatMap.get?_insert_self]; rfl)

/-- **Zero-`hBody` Concrete `CertifiedBindingEntry` for `ixvm.prim.int_bmod` (`k = 1` tick).** -/
def concreteEntry_intBmod {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {fd : Fun} {aNm mNm : String}
    {slope slack maxDepth : Nat} {rInt rLimb : BigRep}
    {cMk cFalse cTrue : CtorInfo} {r0 r1 : IxCC.Fir.Rep}
    (hSlack : 1 ≤ slack)
    (hp : FirBoolPins P cFalse cTrue) (hMkAr : cMk.arity = 2)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : fd.body = firCodeIntBmod cMk cFalse cTrue)
    (fc : Gadgets.FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (iA : SignedNatBigAdapter (F := F) P cert plan s.world rInt)
    (hiA : FirSignedNatAdapterMatches iA cMk cFalse cTrue)
    (lIn : LimbsBigInAdapter (F := F) P cert plan s.world rLimb)
    (ham : aNm ≠ mNm) (hFreshM : mNm ∉ iA.boundNames aNm)
    (hwf : WorldHasFn s.world (qualified (funName g)) [aNm, mNm]
      (iA.unwrapWrap aNm (iA.wrapResultExpr (.call "KernelPrim::int_bmod" (some []) [iA.argExpr aNm, lIn.unwrapExpr mNm]))))
    (hParam : ∀ fd', P.fun? g = some fd' → paramBigReps cert plan (bigFast P cert) g fd' = [rInt, rLimb])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt) :
    CertifiedBindingEntry P cert plan s slope slack maxDepth .primIntBmod :=
  CertifiedBindingEntry.ofIntBmod fc hchk iA lIn ham hFreshM hwf hParam hRet
    fun vA a m ha =>
      ⟨1, hSlack, by rw [hiA.2]; exact firRun_intBmod hp hMkAr hfun hparams hbody m (hiA.1 vA a ha)⟩

/-- Canonical 0-call Fir body for `ixvm.prim.int_bdiv a m` (params `[0, 1]`). -/
def firCodeIntBdiv (cMk cFalse cTrue : CtorInfo) : Code :=
  .bind 2 (.proj 0 cMk.key 0)
    (.bind 3 (.proj 0 cMk.key 1)
      (.bind 4 (.prim .natBeq [.var 1, .lit (.nat 0)])
        (.case 4
          [ .mk cTrue.key
              (.bind 5 (.ctor cFalse [])
                (.bind 6 (.ctor cMk [.var 5, .lit (.nat 0)])
                  (.ret (.var 6))))
          , .mk cFalse.key
              (firCodeNormSign cFalse cTrue 0 2 3 5 6 7
                (.bind 8 (.prim .natMod [.var 3, .var 1])
                  (.bind 9 (.prim .natBeq [.var 8, .lit (.nat 0)])
                    (firCodeBoolNot cFalse cTrue 1 9 10 11
                      (firCodeBoolAnd cFalse cTrue 2 7 11 12 13
                        (.bind 14 (.prim .natDiv [.var 3, .var 1])
                          (.jp 3 [15, 16] false
                            (.bind 17 (.prim .natAdd [.var 1, .lit (.nat 1)])
                              (.bind 18 (.prim .natDiv [.var 17, .lit (.nat 2)])
                                (.bind 19 (.prim .natBle [.var 18, .var 15])
                                  (.case 19
                                    [ .mk cTrue.key
                                        (firCodeNormSign cFalse cTrue 4 7 16 28 29 10
                                          (.bind 11 (.ctor cFalse [])
                                            (.bind 12 (.prim .natAdd [.lit (.nat 0), .lit (.nat 1)])
                                              (firCodeAddNormBody cMk cFalse cTrue 5 10 16 11 12))))
                                    , .mk cFalse.key
                                        (firCodeReturnNormSignedNat cMk cFalse cTrue 7 16 28 29 30) ]
                                    none))))
                            (.case 13
                              [ .mk cTrue.key
                                  (.bind 31 (.prim .natSub [.var 1, .var 8])
                                    (.bind 32 (.prim .natAdd [.var 14, .lit (.nat 1)])
                                      (.jmp 3 [.var 31, .var 32])))
                              , .mk cFalse.key
                                  (.jmp 3 [.var 8, .var 14]) ]
                              none)))))))) ]
          none)))

theorem firRun_intBdiv {P : Program} {g : FunId} {fd : Fun}
    {cMk cFalse cTrue : CtorInfo} {r0 r1 : IxCC.Fir.Rep}
    (hp : FirBoolPins P cFalse cTrue) (hMkAr : cMk.arity = 2)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : fd.body = firCodeIntBdiv cMk cFalse cTrue)
    {vA : Val} {a : Ix.Kernel.SignedNat} (m : Nat)
    (hva : FirSignedNatVal cMk.key cFalse.key cTrue.key vA a) :
    IxCC.Fir.run P 1 g [vA, .lit (.nat m)] =
      .ok (firSignedNat cMk cFalse cTrue (Ix.Kernel.primIntBdiv a m)) := by
  obtain ⟨cMkA, cBA, hMkA, hBA, rfl⟩ := hva
  rw [firRun_unfold hfun (by simp [hparams]), hparams, hbody]
  dsimp only [List.map, IxCC.Fir.bindAll, firCodeIntBdiv]
  rw [firEval_bind_proj2_0 (v0 := .ctor cBA []) (v1 := .lit (.nat a.mag))
        (by simp [IxCC.Src.NatMap.get?_insert]) hMkA]
  rw [firEval_bind_proj2_1 (v0 := .ctor cBA []) (v1 := .lit (.nat a.mag))
        (by simp [IxCC.Src.NatMap.get?_insert]) hMkA]
  rw [firEval_bind_prim (evalRhs_natBeq hp (m := m) (n := 0)
        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
  rw [firEval_case_bool (b := Nat.beq m 0) hp (by simp [IxCC.Src.NatMap.get?_insert_self])]
  unfold Ix.Kernel.primIntBdiv
  cases hm0 : Nat.beq m 0 with
  | true =>
    simp only [↓reduceIte]
    rw [firEval_bind_ctor (vs := []) rfl (by simp [hp.falseArity])]
    rw [firEval_bind_ctor (vs := [.ctor cFalse [], .lit (.nat 0)])
          (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert])
          (by simp [hMkAr])]
    exact firEval_ret_var (by simp [IxCC.Src.NatMap.get?_insert_self]; rfl)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [firEval_normSign (mag := a.mag) hp (by simp [IxCC.Src.NatMap.get?_insert]) hBA
          (by simp [IxCC.Src.NatMap.get?_insert]) (by decide)]
    rw [firEval_bind_prim (evalRhs_natMod (m := a.mag) (n := m)
          (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert])
          (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]))]
    rw [firEval_bind_prim (evalRhs_natBeq hp (m := a.mag % m) (n := 0)
          (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
    rw [firEval_boolNot (a := Nat.beq (a.mag % m) 0) hp (by simp [IxCC.Src.NatMap.get?_insert])]
    rw [firEval_boolAnd (a := if Nat.beq a.mag 0 then false else a.neg)
          (b := !Nat.beq (a.mag % m) 0) hp
          (by simp [IxCC.Src.NatMap.get?_insert]) (by simp [IxCC.Src.NatMap.get?_insert])]
    rw [firEval_bind_prim (evalRhs_natDiv (m := a.mag) (n := m)
          (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert])
          (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]))]
    rw [firEval_jp_nonrec]
    rw [firEval_case_bool (b := ((if Nat.beq a.mag 0 then false else a.neg) && !Nat.beq (a.mag % m) 0))
          hp (by simp [IxCC.Src.NatMap.get?_insert])]
    set sa := if Nat.beq a.mag 0 then false else a.neg
    set rVal : Nat := if (sa && !Nat.beq (a.mag % m) 0) = true then m - a.mag % m else a.mag % m
    set q0Val : Nat := if (sa && !Nat.beq (a.mag % m) 0) = true then a.mag / m + 1 else a.mag / m
    have hstep :
        ∀ (ρMid : Env) (cont : Code),
          ρMid.get? 1 = some (.lit (.nat m)) →
          ρMid.get? 8 = some (.lit (.nat (a.mag % m))) →
          ρMid.get? 14 = some (.lit (.nat (a.mag / m))) →
          IxCC.Fir.eval P 0 ρMid
            [{ id := 3, charged := false, env := ρMid, params := [15, 16], body := cont, isRec := false }]
            (if (sa && !Nat.beq (a.mag % m) 0) = true then
              .bind 31 (.prim .natSub [.var 1, .var 8])
                (.bind 32 (.prim .natAdd [.var 14, .lit (.nat 1)])
                  (.jmp 3 [.var 31, .var 32]))
             else .jmp 3 [.var 8, .var 14]) =
          IxCC.Fir.eval P 0 ((ρMid.insert 15 (.lit (.nat rVal))).insert 16 (.lit (.nat q0Val))) [] cont := by
      intro ρMid cont h1 h8 h14
      cases hcond : (sa && !Nat.beq (a.mag % m) 0) with
      | true =>
        simp only [↓reduceIte]
        rw [firEval_bind_prim (evalRhs_natSub (m := m) (n := a.mag % m)
              (by simp [Arg.eval, h1]) (by simp [Arg.eval, h8]))]
        rw [firEval_bind_prim (evalRhs_natAdd (m := a.mag / m) (n := 1)
              (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert, h14]) rfl)]
        rw [firEval_jmp_head_nonrec (vs := [.lit (.nat (m - a.mag % m)), .lit (.nat (a.mag / m + 1))])
              (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl]
        simp only [IxCC.Fir.bindAll, rVal, q0Val, hcond, ↓reduceIte]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [firEval_jmp_head_nonrec (vs := [.lit (.nat (a.mag % m)), .lit (.nat (a.mag / m))])
              (by simp [IxCC.Fir.evalArgs, Arg.eval, h8, h14]) rfl]
        simp only [IxCC.Fir.bindAll, rVal, q0Val, hcond, Bool.false_eq_true, ↓reduceIte]
    rw [hstep _ _ (by simp [IxCC.Src.NatMap.get?_insert]) (by simp [IxCC.Src.NatMap.get?_insert])
          (by simp [IxCC.Src.NatMap.get?_insert])]
    rw [firEval_bind_prim (evalRhs_natAdd (m := m) (n := 1)
          (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
    rw [firEval_bind_prim (evalRhs_natDiv (m := m + 1) (n := 2)
          (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
    rw [firEval_bind_prim (evalRhs_natBle hp (m := (m + 1) / 2) (n := rVal)
          (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert])
          (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]))]
    rw [firEval_case_bool (b := Nat.ble ((m + 1) / 2) rVal) hp (by simp [IxCC.Src.NatMap.get?_insert_self])]
    cases hhalf : Nat.ble ((m + 1) / 2) rVal with
    | true =>
      simp only [↓reduceIte]
      have h7 : (((((((((((((IxCC.Src.NatMap.leaf.insert 0 (Val.ctor cMkA [Val.ctor cBA [], Val.lit (.nat a.mag)])).insert 1
            (.lit (.nat m))).insert 2 (Val.ctor cBA [])).insert 3 (.lit (.nat a.mag))).insert 4
            (firBoolVal cFalse cTrue false)).insert 7 (firBoolVal cFalse cTrue sa)).insert 8
            (.lit (.nat (a.mag % m)))).insert 9 (firBoolVal cFalse cTrue (Nat.beq (a.mag % m) 0))).insert 11
            (firBoolVal cFalse cTrue (!Nat.beq (a.mag % m) 0))).insert 13
            (firBoolVal cFalse cTrue (sa && !Nat.beq (a.mag % m) 0))).insert 14 (.lit (.nat (a.mag / m)))).insert 15
            (.lit (.nat rVal))).insert 16 (.lit (.nat q0Val)) |>.insert 17 (.lit (.nat (m + 1)))
            |>.insert 18 (.lit (.nat ((m + 1) / 2))) |>.insert 19 (firBoolVal cFalse cTrue true)).get? 7 =
          some (.ctor (if sa then cTrue else cFalse) []) := by
        simp only [IxCC.Src.NatMap.get?_insert, Nat.reduceEqDiff, ↓reduceIte, firBoolVal]
        cases sa <;> rfl
      have h7Key : (if sa then cTrue else cFalse).key = if sa then cTrue.key else cFalse.key := by
        cases sa <;> rfl
      rw [firEval_normSign (mag := q0Val) hp h7 h7Key (by simp [IxCC.Src.NatMap.get?_insert]) (by decide)]
      rw [firEval_bind_ctor (vs := []) rfl (by simp [hp.falseArity])]
      rw [firEval_bind_prim (evalRhs_natAdd (m := 0) (n := 1) rfl rfl)]
      rw [firEval_addNormBody (sa := if Nat.beq q0Val 0 then false else sa) (ma := q0Val)
            (sb := false) (mb := 1) hp hMkAr
            (by simp [IxCC.Src.NatMap.get?_insert])
            (by simp [IxCC.Src.NatMap.get?_insert])
            (by simp [IxCC.Src.NatMap.get?_insert, firBoolVal])
            (by simp [IxCC.Src.NatMap.get?_insert])
            (by decide)]
      unfold Ix.Kernel.primIntAdd Ix.Kernel.SignedNat.norm
      cases hq0 : Nat.beq q0Val 0 with
      | true =>
        have hq0z : q0Val = 0 := Nat.eq_of_beq_eq_true hq0
        simp [hq0z]
      | false =>
        simp [hq0]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact firEval_returnNormSignedNat (neg := sa) (mag := q0Val) hp hMkAr
        (by simp [IxCC.Src.NatMap.get?_insert])
        (by simp [IxCC.Src.NatMap.get?_insert]) (by decide) (by decide)

/-- **Zero-`hBody` Concrete `CertifiedBindingEntry` for `ixvm.prim.int_bdiv` (`k = 1` tick).** -/
def concreteEntry_intBdiv {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {fd : Fun} {aNm mNm : String}
    {slope slack maxDepth : Nat} {rInt rLimb : BigRep}
    {cMk cFalse cTrue : CtorInfo} {r0 r1 : IxCC.Fir.Rep}
    (hSlack : 1 ≤ slack)
    (hp : FirBoolPins P cFalse cTrue) (hMkAr : cMk.arity = 2)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : fd.body = firCodeIntBdiv cMk cFalse cTrue)
    (fc : Gadgets.FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (iA : SignedNatBigAdapter (F := F) P cert plan s.world rInt)
    (hiA : FirSignedNatAdapterMatches iA cMk cFalse cTrue)
    (lIn : LimbsBigInAdapter (F := F) P cert plan s.world rLimb)
    (ham : aNm ≠ mNm) (hFreshM : mNm ∉ iA.boundNames aNm)
    (hwf : WorldHasFn s.world (qualified (funName g)) [aNm, mNm]
      (iA.unwrapWrap aNm (iA.wrapResultExpr (.call "KernelPrim::int_bdiv" (some []) [iA.argExpr aNm, lIn.unwrapExpr mNm]))))
    (hParam : ∀ fd', P.fun? g = some fd' → paramBigReps cert plan (bigFast P cert) g fd' = [rInt, rLimb])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt) :
    CertifiedBindingEntry P cert plan s slope slack maxDepth .primIntBdiv :=
  CertifiedBindingEntry.ofIntBdiv fc hchk iA lIn ham hFreshM hwf hParam hRet
    fun vA a m ha =>
      ⟨1, hSlack, by rw [hiA.2]; exact firRun_intBdiv hp hMkAr hfun hparams hbody m (hiA.1 vA a ha)⟩

/-! ### 2.13 `ixvm.prim.str_utf8_encode` (`k = 1` tick) -/

/-- Canonical 0-call Fir body for `ixvm.prim.str_utf8_encode` (`primUtf8EncodePrepend`, params `[0, 1]`). -/
def firCodeStrUtf8Encode (cCons cFalse cTrue : CtorInfo) : Code :=
  .bind 2 (.prim .natBle [.var 0, .lit (.nat 127)])
    (.case 2
      [ .mk cTrue.key
          (.bind 3 (.ctor cCons [.var 0, .var 1]) (.ret (.var 3)))
      , .mk cFalse.key
          (.bind 3 (.prim .natBle [.var 0, .lit (.nat 2047)])
            (.case 3
              [ .mk cTrue.key
                  (.bind 4 (.prim .natMod [.var 0, .lit (.nat 64)])
                    (.bind 5 (.prim .natAdd [.var 4, .lit (.nat 128)])
                      (.bind 6 (.prim .natDiv [.var 0, .lit (.nat 64)])
                        (.bind 7 (.prim .natMod [.var 6, .lit (.nat 32)])
                          (.bind 8 (.prim .natAdd [.var 7, .lit (.nat 192)])
                            (.bind 9 (.ctor cCons [.var 5, .var 1])
                              (.bind 10 (.ctor cCons [.var 8, .var 9])
                                (.ret (.var 10)))))))))
              , .mk cFalse.key
                  (.bind 4 (.prim .natBle [.var 0, .lit (.nat 65535)])
                    (.case 4
                      [ .mk cTrue.key
                          (.bind 5 (.prim .natMod [.var 0, .lit (.nat 64)])
                            (.bind 6 (.prim .natAdd [.var 5, .lit (.nat 128)])
                              (.bind 7 (.prim .natDiv [.var 0, .lit (.nat 64)])
                                (.bind 8 (.prim .natMod [.var 7, .lit (.nat 64)])
                                  (.bind 9 (.prim .natAdd [.var 8, .lit (.nat 128)])
                                    (.bind 10 (.prim .natDiv [.var 0, .lit (.nat 4096)])
                                      (.bind 11 (.prim .natMod [.var 10, .lit (.nat 16)])
                                        (.bind 12 (.prim .natAdd [.var 11, .lit (.nat 224)])
                                          (.bind 13 (.ctor cCons [.var 6, .var 1])
                                            (.bind 14 (.ctor cCons [.var 9, .var 13])
                                              (.bind 15 (.ctor cCons [.var 12, .var 14])
                                                (.ret (.var 15)))))))))))))
                      , .mk cFalse.key
                          (.bind 5 (.prim .natMod [.var 0, .lit (.nat 64)])
                            (.bind 6 (.prim .natAdd [.var 5, .lit (.nat 128)])
                              (.bind 7 (.prim .natDiv [.var 0, .lit (.nat 64)])
                                (.bind 8 (.prim .natMod [.var 7, .lit (.nat 64)])
                                  (.bind 9 (.prim .natAdd [.var 8, .lit (.nat 128)])
                                    (.bind 10 (.prim .natDiv [.var 0, .lit (.nat 4096)])
                                      (.bind 11 (.prim .natMod [.var 10, .lit (.nat 64)])
                                        (.bind 12 (.prim .natAdd [.var 11, .lit (.nat 128)])
                                          (.bind 13 (.prim .natDiv [.var 0, .lit (.nat 262144)])
                                            (.bind 14 (.prim .natMod [.var 13, .lit (.nat 8)])
                                              (.bind 15 (.prim .natAdd [.var 14, .lit (.nat 240)])
                                                (.bind 16 (.ctor cCons [.var 6, .var 1])
                                                  (.bind 17 (.ctor cCons [.var 9, .var 16])
                                                    (.bind 18 (.ctor cCons [.var 12, .var 17])
                                                      (.bind 19 (.ctor cCons [.var 15, .var 18])
                                                        (.ret (.var 19))))))))))))))))) ]
                      none)) ]
              none)) ]
      none)

private theorem uint8_ofNat_toNat_of_lt {n : Nat} (h : n < 256) :
    (UInt8.ofNat n).toNat = n := by
  simp [UInt8.toNat_ofNat', Nat.mod_eq_of_lt h]

theorem firRun_strUtf8Encode {P : Program} {g : FunId} {fd : Fun}
    {cNil cCons cFalse cTrue : CtorInfo} {r0 r1 : IxCC.Fir.Rep}
    (hp : FirBoolPins P cFalse cTrue) (hConsAr : cCons.arity = 2)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : fd.body = firCodeStrUtf8Encode cCons cFalse cTrue)
    (ch : Char) (bs : List UInt8) :
    IxCC.Fir.run P 1 g [.lit (.nat ch.toNat), firByteList cNil cCons bs] =
      .ok (firByteList cNil cCons (Ix.Kernel.primUtf8EncodePrepend ch.toNat bs)) := by
  rw [firRun_unfold hfun (by simp [hparams]), hparams, hbody]
  dsimp only [List.map, IxCC.Fir.bindAll, firCodeStrUtf8Encode]
  rw [firEval_bind_prim (evalRhs_natBle hp (m := ch.toNat) (n := 127)
        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
  rw [firEval_case_bool (b := Nat.ble ch.toNat 127) hp (by simp [IxCC.Src.NatMap.get?_insert_self])]
  unfold Ix.Kernel.primUtf8EncodePrepend
  cases h1 : Nat.ble ch.toNat 127 with
  | true =>
    have hlt : ch.toNat < 256 := by have := Nat.le_of_ble_eq_true h1; omega
    simp only [↓reduceIte, firByteList, uint8_ofNat_toNat_of_lt hlt]
    rw [firEval_bind_ctor (vs := [.lit (.nat ch.toNat), firByteList cNil cCons bs])
          (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert])
          (by simp [hConsAr])]
    exact firEval_ret_var (by simp [IxCC.Src.NatMap.get?_insert_self])
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [firEval_bind_prim (evalRhs_natBle hp (m := ch.toNat) (n := 2047)
          (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
    rw [firEval_case_bool (b := Nat.ble ch.toNat 2047) hp (by simp [IxCC.Src.NatMap.get?_insert_self])]
    cases h2 : Nat.ble ch.toNat 2047 with
    | true =>
      simp only [↓reduceIte, firByteList,
        uint8_ofNat_toNat_of_lt (show ch.toNat / 64 % 32 + 192 < 256 by omega),
        uint8_ofNat_toNat_of_lt (show ch.toNat % 64 + 128 < 256 by omega)]
      rw [firEval_bind_prim (evalRhs_natMod (m := ch.toNat) (n := 64) (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
      rw [firEval_bind_prim (evalRhs_natAdd (m := ch.toNat % 64) (n := 128) (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
      rw [firEval_bind_prim (evalRhs_natDiv (m := ch.toNat) (n := 64) (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
      rw [firEval_bind_prim (evalRhs_natMod (m := ch.toNat / 64) (n := 32) (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
      rw [firEval_bind_prim (evalRhs_natAdd (m := ch.toNat / 64 % 32) (n := 192) (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
      rw [firEval_bind_ctor (vs := [.lit (.nat (ch.toNat % 64 + 128)), firByteList cNil cCons bs])
            (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert]) (by simp [hConsAr])]
      rw [firEval_bind_ctor (vs := [.lit (.nat (ch.toNat / 64 % 32 + 192)),
              .ctor cCons [.lit (.nat (ch.toNat % 64 + 128)), firByteList cNil cCons bs]])
            (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert]) (by simp [hConsAr])]
      exact firEval_ret_var (by simp [IxCC.Src.NatMap.get?_insert_self])
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [firEval_bind_prim (evalRhs_natBle hp (m := ch.toNat) (n := 65535)
            (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
      rw [firEval_case_bool (b := Nat.ble ch.toNat 65535) hp (by simp [IxCC.Src.NatMap.get?_insert_self])]
      cases h3 : Nat.ble ch.toNat 65535 with
      | true =>
        simp only [↓reduceIte, firByteList,
          uint8_ofNat_toNat_of_lt (show ch.toNat / 4096 % 16 + 224 < 256 by omega),
          uint8_ofNat_toNat_of_lt (show ch.toNat / 64 % 64 + 128 < 256 by omega),
          uint8_ofNat_toNat_of_lt (show ch.toNat % 64 + 128 < 256 by omega)]
        rw [firEval_bind_prim (evalRhs_natMod (m := ch.toNat) (n := 64) (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
        rw [firEval_bind_prim (evalRhs_natAdd (m := ch.toNat % 64) (n := 128) (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
        rw [firEval_bind_prim (evalRhs_natDiv (m := ch.toNat) (n := 64) (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
        rw [firEval_bind_prim (evalRhs_natMod (m := ch.toNat / 64) (n := 64) (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
        rw [firEval_bind_prim (evalRhs_natAdd (m := ch.toNat / 64 % 64) (n := 128) (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
        rw [firEval_bind_prim (evalRhs_natDiv (m := ch.toNat) (n := 4096) (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
        rw [firEval_bind_prim (evalRhs_natMod (m := ch.toNat / 4096) (n := 16) (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
        rw [firEval_bind_prim (evalRhs_natAdd (m := ch.toNat / 4096 % 16) (n := 224) (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
        rw [firEval_bind_ctor (vs := [.lit (.nat (ch.toNat % 64 + 128)), firByteList cNil cCons bs])
              (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert]) (by simp [hConsAr])]
        rw [firEval_bind_ctor (vs := [.lit (.nat (ch.toNat / 64 % 64 + 128)),
                .ctor cCons [.lit (.nat (ch.toNat % 64 + 128)), firByteList cNil cCons bs]])
              (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert]) (by simp [hConsAr])]
        rw [firEval_bind_ctor (vs := [.lit (.nat (ch.toNat / 4096 % 16 + 224)),
                .ctor cCons [.lit (.nat (ch.toNat / 64 % 64 + 128)),
                  .ctor cCons [.lit (.nat (ch.toNat % 64 + 128)), firByteList cNil cCons bs]]])
              (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert]) (by simp [hConsAr])]
        exact firEval_ret_var (by simp [IxCC.Src.NatMap.get?_insert_self])
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, firByteList,
          uint8_ofNat_toNat_of_lt (show ch.toNat / 262144 % 8 + 240 < 256 by omega),
          uint8_ofNat_toNat_of_lt (show ch.toNat / 4096 % 64 + 128 < 256 by omega),
          uint8_ofNat_toNat_of_lt (show ch.toNat / 64 % 64 + 128 < 256 by omega),
          uint8_ofNat_toNat_of_lt (show ch.toNat % 64 + 128 < 256 by omega)]
        rw [firEval_bind_prim (evalRhs_natMod (m := ch.toNat) (n := 64) (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
        rw [firEval_bind_prim (evalRhs_natAdd (m := ch.toNat % 64) (n := 128) (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
        rw [firEval_bind_prim (evalRhs_natDiv (m := ch.toNat) (n := 64) (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
        rw [firEval_bind_prim (evalRhs_natMod (m := ch.toNat / 64) (n := 64) (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
        rw [firEval_bind_prim (evalRhs_natAdd (m := ch.toNat / 64 % 64) (n := 128) (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
        rw [firEval_bind_prim (evalRhs_natDiv (m := ch.toNat) (n := 4096) (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
        rw [firEval_bind_prim (evalRhs_natMod (m := ch.toNat / 4096) (n := 64) (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
        rw [firEval_bind_prim (evalRhs_natAdd (m := ch.toNat / 4096 % 64) (n := 128) (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
        rw [firEval_bind_prim (evalRhs_natDiv (m := ch.toNat) (n := 262144) (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
        rw [firEval_bind_prim (evalRhs_natMod (m := ch.toNat / 262144) (n := 8) (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
        rw [firEval_bind_prim (evalRhs_natAdd (m := ch.toNat / 262144 % 8) (n := 240) (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
        rw [firEval_bind_ctor (vs := [.lit (.nat (ch.toNat % 64 + 128)), firByteList cNil cCons bs])
              (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert]) (by simp [hConsAr])]
        rw [firEval_bind_ctor (vs := [.lit (.nat (ch.toNat / 64 % 64 + 128)),
                .ctor cCons [.lit (.nat (ch.toNat % 64 + 128)), firByteList cNil cCons bs]])
              (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert]) (by simp [hConsAr])]
        rw [firEval_bind_ctor (vs := [.lit (.nat (ch.toNat / 4096 % 64 + 128)),
                .ctor cCons [.lit (.nat (ch.toNat / 64 % 64 + 128)),
                  .ctor cCons [.lit (.nat (ch.toNat % 64 + 128)), firByteList cNil cCons bs]]])
              (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert]) (by simp [hConsAr])]
        rw [firEval_bind_ctor (vs := [.lit (.nat (ch.toNat / 262144 % 8 + 240)),
                .ctor cCons [.lit (.nat (ch.toNat / 4096 % 64 + 128)),
                  .ctor cCons [.lit (.nat (ch.toNat / 64 % 64 + 128)),
                    .ctor cCons [.lit (.nat (ch.toNat % 64 + 128)), firByteList cNil cCons bs]]]])
              (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert]) (by simp [hConsAr])]
        exact firEval_ret_var (by simp [IxCC.Src.NatMap.get?_insert_self])

/-- Helper predicate tying a `ByteStreamBigAdapter` to canonical `firByteList cNil cCons`. -/
def FirByteStreamAdapterMatches {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {rStream : BigRep}
    (sA : ByteStreamBigAdapter (F := F) P cert plan world rStream)
    (cNil cCons : CtorInfo) : Prop :=
  (∀ v bs, sA.firBytes v bs → v = firByteList cNil cCons bs) ∧
  (∀ bs, sA.firOut bs = firByteList cNil cCons bs)

/-- **Zero-`hBody` Concrete `CertifiedBindingEntry` for `ixvm.prim.str_utf8_encode` (`k = 1` tick).** -/
def concreteEntry_strUtf8Encode {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {fd : Fun} {cpNm tlNm : String}
    {slope slack maxDepth : Nat} {rCh rStream : BigRep}
    {cNil cCons cFalse cTrue : CtorInfo} {r0 r1 : IxCC.Fir.Rep}
    (hSlack : 1 ≤ slack)
    (hp : FirBoolPins P cFalse cTrue) (hConsAr : cCons.arity = 2)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : fd.body = firCodeStrUtf8Encode cCons cFalse cTrue)
    (fc : Gadgets.FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (cA : CharBigInAdapter (F := F) P cert plan s.world rCh)
    (hcA : ∀ v ch, cA.firChar v ch → v = .lit (.nat ch.toNat))
    (sA : ByteStreamBigAdapter (F := F) P cert plan s.world rStream)
    (hsA : FirByteStreamAdapterMatches sA cNil cCons)
    (hct : cpNm ≠ tlNm)
    (hwf : WorldHasFn s.world (qualified (funName g)) [cpNm, tlNm]
      (sA.wrapExpr (.call "KernelPrim::utf8_encode_prepend" (some []) [cA.unwrapExpr cpNm, sA.unwrapExpr tlNm])))
    (hParam : ∀ fd', P.fun? g = some fd' → paramBigReps cert plan (bigFast P cert) g fd' = [rCh, rStream])
    (hRet : retBigRep cert plan (bigFast P cert) g = rStream) :
    CertifiedBindingEntry P cert plan s slope slack maxDepth .primStrUtf8Encode :=
  CertifiedBindingEntry.ofStrUtf8Encode fc hchk cA sA hct hwf hParam hRet
    fun vCh vTl ch bs hch hbs =>
      ⟨1, hSlack, by
        rw [hcA vCh ch hch, hsA.1 vTl bs hbs, hsA.2]
        exact firRun_strUtf8Encode hp hConsAr hfun hparams hbody ch bs⟩

end ConcreteO1Bindings

/-! ## Section 3: Concrete Recursive `ixvm.prim.str_*` Bindings (4/4 — Exact Linear Fir Ticks, ZERO `hBody`) -/

section ConcreteRecursiveStrBindings

variable {F : Type} [Field F] [DecidableEq F]

/-! ### 3.0 Recursive Call / Tail-Call / Recursive Join-Point Helpers -/

theorem firEval_bind_call {P : Program} {k : Nat} {ρ : Env} {J : List IxCC.Fir.JEntry}
    {x : IxCC.Fir.Var} {f : FunId} {as : List Arg} {c' : Code} {vs : List Val} {v : Val}
    (hargs : IxCC.Fir.evalArgs ρ as = some vs)
    (hcall : IxCC.Fir.run P k f vs = .ok v) :
    IxCC.Fir.eval P k ρ J (.bind x (.call f as) c') =
      IxCC.Fir.eval P k (ρ.insert x v) J c' := by
  rw [IxCC.Fir.eval]
  simp only [hargs]
  change (match IxCC.Fir.run P k f vs with
    | .ok v => IxCC.Fir.eval P k (ρ.insert x v) J c'
    | .timeout => .timeout
    | .resource r => .resource r
    | .trap => .trap
    | .stuck => .stuck) = _
  rw [hcall]

theorem firEval_tcall {P : Program} {k : Nat} {ρ : Env} {J : List IxCC.Fir.JEntry}
    {f : FunId} {as : List Arg} {vs : List Val}
    (hargs : IxCC.Fir.evalArgs ρ as = some vs) :
    IxCC.Fir.eval P k ρ J (.tcall f as) = IxCC.Fir.run P k f vs := by
  rw [IxCC.Fir.eval]
  simp only [hargs]
  rfl

theorem firEval_jp_rec {P : Program} {k : Nat} {ρ : Env} {J : List IxCC.Fir.JEntry}
    {j : IxCC.Fir.JoinId} {ps : List IxCC.Fir.Var} {b c' : Code} :
    IxCC.Fir.eval P k ρ J (.jp j ps true b c') =
      IxCC.Fir.eval P k ρ
        ({ id := j, charged := false, env := ρ, params := ps, body := b, isRec := true } :: J) c' := by
  rw [IxCC.Fir.eval]

theorem firEval_jmp_head_rec_uncharged {P : Program} {k : Nat} {ρ ρj : Env} {rest : List IxCC.Fir.JEntry}
    {j : IxCC.Fir.JoinId} {ps : List IxCC.Fir.Var} {b : Code} {as : List Arg} {vs : List Val}
    (hargs : IxCC.Fir.evalArgs ρ as = some vs) (hlen : vs.length = ps.length) :
    IxCC.Fir.eval P k ρ
        ({ id := j, charged := false, env := ρj, params := ps, body := b, isRec := true } :: rest)
        (.jmp j as) =
      IxCC.Fir.eval P k (IxCC.Fir.bindAll ρj ps vs)
        ({ id := j, charged := true, env := ρj, params := ps, body := b, isRec := true } :: rest) b := by
  have hlk : IxCC.Fir.lookupJ j
      ({ id := j, charged := false, env := ρj, params := ps, body := b, isRec := true } :: rest) =
      some ({ id := j, charged := false, env := ρj, params := ps, body := b, isRec := true }, rest) := by
    simp [IxCC.Fir.lookupJ]
  rw [IxCC.Fir.eval]
  split
  · next e' rest' vs' h1 h2 =>
    rw [hlk] at h1; rw [hargs] at h2
    cases h1; cases h2
    simp only [hlen, Bool.false_eq_true, IxCC.Fir.JEntry.after, ↓reduceIte, ↓reduceDIte]
  · next h =>
    exfalso; exact h _ _ _ hlk hargs

theorem firEval_jmp_head_rec_charged {P : Program} {k : Nat} {ρ ρj : Env} {rest : List IxCC.Fir.JEntry}
    {j : IxCC.Fir.JoinId} {ps : List IxCC.Fir.Var} {b : Code} {as : List Arg} {vs : List Val}
    (hargs : IxCC.Fir.evalArgs ρ as = some vs) (hlen : vs.length = ps.length) :
    IxCC.Fir.eval P (k + 1) ρ
        ({ id := j, charged := true, env := ρj, params := ps, body := b, isRec := true } :: rest)
        (.jmp j as) =
      IxCC.Fir.eval P k (IxCC.Fir.bindAll ρj ps vs)
        ({ id := j, charged := true, env := ρj, params := ps, body := b, isRec := true } :: rest) b := by
  have hlk : IxCC.Fir.lookupJ j
      ({ id := j, charged := true, env := ρj, params := ps, body := b, isRec := true } :: rest) =
      some ({ id := j, charged := true, env := ρj, params := ps, body := b, isRec := true }, rest) := by
    simp [IxCC.Fir.lookupJ]
  rw [IxCC.Fir.eval]
  split
  · next e' rest' vs' h1 h2 =>
    rw [hlk] at h1; rw [hargs] at h2
    cases h1; cases h2
    simp only [hlen, IxCC.Fir.JEntry.after, ↓reduceIte, ↓reduceDIte]
  · next h =>
    exfalso; exact h _ _ _ hlk hargs

theorem firEval_case_byteList_nil {P : Program} {k : Nat} {ρ : Env} {J : List IxCC.Fir.JEntry}
    {cNil cCons : CtorInfo} {x : IxCC.Fir.Var} {cN cC : Code}
    (hx : ρ.get? x = some (firByteList cNil cCons [])) :
    IxCC.Fir.eval P k ρ J (.case x [.mk cNil.key cN, .mk cCons.key cC] none) =
      IxCC.Fir.eval P k ρ J cN := by
  rw [IxCC.Fir.eval]
  simp only [hx, firByteList, Val.asCtor]
  rw [IxCC.Fir.evalAlts]
  simp only [↓reduceIte]

theorem firEval_case_byteList_cons {P : Program} {k : Nat} {ρ : Env} {J : List IxCC.Fir.JEntry}
    {cNil cCons : CtorInfo} {x : IxCC.Fir.Var} {cN cC : Code} {vs : List Val}
    (hne : cNil.key ≠ cCons.key)
    (hx : ρ.get? x = some (.ctor cCons vs)) :
    IxCC.Fir.eval P k ρ J (.case x [.mk cNil.key cN, .mk cCons.key cC] none) =
      IxCC.Fir.eval P k ρ J cC := by
  rw [IxCC.Fir.eval]
  simp only [hx, Val.asCtor]
  rw [IxCC.Fir.evalAlts]
  simp only [hne, ↓reduceIte]
  rw [IxCC.Fir.evalAlts]
  simp only [↓reduceIte]

theorem firEval_case_byteList {P : Program} {k : Nat} {ρ : Env} {J : List IxCC.Fir.JEntry}
    {cNil cCons : CtorInfo} {x : IxCC.Fir.Var} {cN cC : Code} (bs : List UInt8)
    (hne : cNil.key ≠ cCons.key)
    (hx : ρ.get? x = some (firByteList cNil cCons bs)) :
    IxCC.Fir.eval P k ρ J (.case x [.mk cNil.key cN, .mk cCons.key cC] none) =
      match bs with
      | [] => IxCC.Fir.eval P k ρ J cN
      | _ :: _ => IxCC.Fir.eval P k ρ J cC := by
  cases bs with
  | nil => exact firEval_case_byteList_nil hx
  | cons b rest => exact firEval_case_byteList_cons hne hx

/-! ### 3.1 `ixvm.prim.str_byte_size` (`k = sa.length + 1` ticks) -/

/-- Canonical self-recursive Fir body for `ixvm.prim.str_byte_size` (param `[0]`). -/
def firCodeStrByteSize (g : FunId) (cNil cCons : CtorInfo) : Code :=
  .case 0
    [ .mk cNil.key (.ret (.lit (.nat 0)))
    , .mk cCons.key
        (.bind 1 (.proj 0 cCons.key 1)
          (.bind 2 (.call g [.var 1])
            (.bind 3 (.prim .natAdd [.var 2, .lit (.nat 1)])
              (.ret (.var 3))))) ]
    none

theorem firRun_strByteSize {P : Program} {g : FunId} {fd : Fun}
    {cNil cCons : CtorInfo} {r0 : IxCC.Fir.Rep}
    (hne : cNil.key ≠ cCons.key)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0)])
    (hbody : fd.body = firCodeStrByteSize g cNil cCons) :
    ∀ sa : List UInt8,
      IxCC.Fir.run P (sa.length + 1) g [firByteList cNil cCons sa] =
        .ok (.lit (.nat (Ix.Kernel.primBytesLen sa)))
  | [] => by
    rw [firRun_unfold hfun (by simp [hparams]), hparams, hbody]
    dsimp only [List.map, IxCC.Fir.bindAll, firCodeStrByteSize]
    rw [firEval_case_byteList_nil (by simp [IxCC.Src.NatMap.get?_insert_self])]
    exact firEval_ret_lit
  | b :: rest => by
    have ih := firRun_strByteSize hne hfun hparams hbody rest
    rw [List.length_cons, firRun_unfold hfun (by simp [hparams]), hparams, hbody]
    dsimp only [List.map, IxCC.Fir.bindAll, firCodeStrByteSize]
    rw [firEval_case_byteList_cons hne (by simp [IxCC.Src.NatMap.get?_insert_self, firByteList]; rfl)]
    rw [firEval_bind_proj2_1 (v0 := .lit (.nat b.toNat)) (v1 := firByteList cNil cCons rest)
          (by simp [IxCC.Src.NatMap.get?_insert_self, firByteList]) rfl]
    rw [firEval_bind_call (vs := [firByteList cNil cCons rest])
          (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert_self]) ih]
    rw [firEval_bind_prim (evalRhs_natAdd (m := Ix.Kernel.primBytesLen rest) (n := 1)
          (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert_self]) rfl)]
    exact firEval_ret_var (by simp [IxCC.Src.NatMap.get?_insert_self, Ix.Kernel.primBytesLen])

/-- **Zero-`hBody` Concrete `CertifiedBindingEntry` for `ixvm.prim.str_byte_size` (`.bigNat` output,
exact `k = sa.length + 1` ticks).** -/
def concreteEntry_strByteSizeBigNat {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {fd : Fun} {aNm : String}
    {slope slack maxDepth : Nat} {rStream : BigRep}
    {cNil cCons : CtorInfo} {r0 : IxCC.Fir.Rep}
    (hne : cNil.key ≠ cCons.key)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0)])
    (hbody : fd.body = firCodeStrByteSize g cNil cCons)
    (hMax : maxDepth ≤ natLimit)
    (fc : Gadgets.FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (sA : ByteStreamBigAdapter (F := F) P cert plan s.world rStream)
    (hsA : FirByteStreamAdapterMatches sA cNil cCons)
    (hwf : WorldHasFn s.world (qualified (funName g)) [aNm]
      (.call "KernelPrim::klimbs_of_field" (some [])
        [.call "KernelPrim::bytestream_len" (some []) [sA.unwrapExpr aNm]]))
    (hParam : ∀ fd', P.fun? g = some fd' → paramBigReps cert plan (bigFast P cert) g fd' = [rStream])
    (hRet : retBigRep cert plan (bigFast P cert) g = .bigNat) :
    CertifiedBindingEntry P cert plan s slope slack maxDepth .primStrByteSize :=
  CertifiedBindingEntry.ofStrByteSizeBigNat hMax fc hchk sA hwf hParam hRet
    fun d' vA sa hsa hlen =>
      ⟨sa.length + 1,
       by have h1 : sa.length + 1 ≤ d' + 1 := Nat.add_le_add_right hlen 1
          have h2 : d' + 1 ≤ (slope + 1) * (d' + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos slope)
          omega,
       by rw [hsA.1 vA sa hsa]; exact firRun_strByteSize hne hfun hparams hbody sa⟩

/-- **Zero-`hBody` Concrete `CertifiedBindingEntry` for `ixvm.prim.str_byte_size` (`.base (.nat bOut)`
output, exact `k = sa.length + 1` ticks).** -/
def concreteEntry_strByteSizeField {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {fd : Fun} {aNm : String}
    {slope slack maxDepth bOut : Nat} {rStream : BigRep}
    {cNil cCons : CtorInfo} {r0 : IxCC.Fir.Rep}
    (hne : cNil.key ≠ cCons.key)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0)])
    (hbody : fd.body = firCodeStrByteSize g cNil cCons)
    (hMax : maxDepth ≤ min bOut natLimit)
    (fc : Gadgets.FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (sA : ByteStreamBigAdapter (F := F) P cert plan s.world rStream)
    (hsA : FirByteStreamAdapterMatches sA cNil cCons)
    (hwf : WorldHasFn s.world (qualified (funName g)) [aNm]
      (.call "KernelPrim::bytestream_len" (some []) [sA.unwrapExpr aNm]))
    (hParam : ∀ fd', P.fun? g = some fd' → paramBigReps cert plan (bigFast P cert) g fd' = [rStream])
    (hRet : retBigRep cert plan (bigFast P cert) g = .base (.nat bOut)) :
    CertifiedBindingEntry P cert plan s slope slack maxDepth .primStrByteSize :=
  CertifiedBindingEntry.ofStrByteSizeField hMax fc hchk sA hwf hParam hRet
    fun d' vA sa hsa hlen =>
      ⟨sa.length + 1,
       by have h1 : sa.length + 1 ≤ d' + 1 := Nat.add_le_add_right hlen 1
          have h2 : d' + 1 ≤ (slope + 1) * (d' + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos slope)
          omega,
       by rw [hsA.1 vA sa hsa]; exact firRun_strByteSize hne hfun hparams hbody sa⟩

/-! ### 3.2 `ixvm.prim.str_append` (`k = sa.length + 1` ticks) -/

/-- Canonical self-recursive Fir body for `ixvm.prim.str_append` (params `[0, 1]`). -/
def firCodeStrAppend (g : FunId) (cNil cCons : CtorInfo) : Code :=
  .case 0
    [ .mk cNil.key (.ret (.var 1))
    , .mk cCons.key
        (.bind 2 (.proj 0 cCons.key 0)
          (.bind 3 (.proj 0 cCons.key 1)
            (.bind 4 (.call g [.var 3, .var 1])
              (.bind 5 (.ctor cCons [.var 2, .var 4])
                (.ret (.var 5)))))) ]
    none

theorem firRun_strAppend {P : Program} {g : FunId} {fd : Fun}
    {cNil cCons : CtorInfo} {r0 r1 : IxCC.Fir.Rep}
    (hne : cNil.key ≠ cCons.key) (hConsAr : cCons.arity = 2)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : fd.body = firCodeStrAppend g cNil cCons) :
    ∀ (sa sb : List UInt8),
      IxCC.Fir.run P (sa.length + 1) g [firByteList cNil cCons sa, firByteList cNil cCons sb] =
        .ok (firByteList cNil cCons (Ix.Kernel.primBytesAppend sa sb))
  | [], sb => by
    rw [firRun_unfold hfun (by simp [hparams]), hparams, hbody]
    dsimp only [List.map, IxCC.Fir.bindAll, firCodeStrAppend]
    rw [firEval_case_byteList_nil (by simp [IxCC.Src.NatMap.get?_insert])]
    exact firEval_ret_var (by simp [IxCC.Src.NatMap.get?_insert, Ix.Kernel.primBytesAppend])
  | b :: rest, sb => by
    have ih := firRun_strAppend hne hConsAr hfun hparams hbody rest sb
    rw [List.length_cons, firRun_unfold hfun (by simp [hparams]), hparams, hbody]
    dsimp only [List.map, IxCC.Fir.bindAll, firCodeStrAppend]
    rw [firEval_case_byteList_cons hne (by simp [IxCC.Src.NatMap.get?_insert, firByteList]; rfl)]
    rw [firEval_bind_proj2_0 (v0 := .lit (.nat b.toNat)) (v1 := firByteList cNil cCons rest)
          (by simp [IxCC.Src.NatMap.get?_insert, firByteList]) rfl]
    rw [firEval_bind_proj2_1 (v0 := .lit (.nat b.toNat)) (v1 := firByteList cNil cCons rest)
          (by simp [IxCC.Src.NatMap.get?_insert, firByteList]) rfl]
    rw [firEval_bind_call (vs := [firByteList cNil cCons rest, firByteList cNil cCons sb])
          (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert]) ih]
    rw [firEval_bind_ctor
          (vs := [.lit (.nat b.toNat), firByteList cNil cCons (Ix.Kernel.primBytesAppend rest sb)])
          (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert])
          (by simp [hConsAr])]
    exact firEval_ret_var (by simp [IxCC.Src.NatMap.get?_insert_self, Ix.Kernel.primBytesAppend, firByteList])

/-- **Zero-`hBody` Concrete `CertifiedBindingEntry` for `ixvm.prim.str_append` (exact `k = sa.length + 1` ticks).** -/
def concreteEntry_strAppend {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {fd : Fun} {aNm bNm : String}
    {slope slack maxDepth : Nat} {rStream : BigRep}
    {cNil cCons : CtorInfo} {r0 r1 : IxCC.Fir.Rep}
    (hne : cNil.key ≠ cCons.key) (hConsAr : cCons.arity = 2)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : fd.body = firCodeStrAppend g cNil cCons)
    (fc : Gadgets.FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (sA : ByteStreamBigAdapter (F := F) P cert plan s.world rStream)
    (hsA : FirByteStreamAdapterMatches sA cNil cCons)
    (hab : aNm ≠ bNm)
    (hwf : WorldHasFn s.world (qualified (funName g)) [aNm, bNm]
      (sA.wrapExpr (.call "KernelPrim::bytestream_concat" (some []) [sA.unwrapExpr aNm, sA.unwrapExpr bNm])))
    (hParam : ∀ fd', P.fun? g = some fd' → paramBigReps cert plan (bigFast P cert) g fd' = [rStream, rStream])
    (hRet : retBigRep cert plan (bigFast P cert) g = rStream) :
    CertifiedBindingEntry P cert plan s slope slack maxDepth .primStrAppend :=
  CertifiedBindingEntry.ofStrAppend fc hchk sA hab hwf hParam hRet
    fun d' vA vB sa sb hsa hsb hlen =>
      ⟨sa.length + 1,
       by have h1 : sa.length + 1 ≤ d' + 1 := Nat.add_le_add_right hlen 1
          have h2 : d' + 1 ≤ (slope + 1) * (d' + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos slope)
          omega,
       by rw [hsA.1 vA sa hsa, hsA.1 vB sb hsb, hsA.2]
          exact firRun_strAppend hne hConsAr hfun hparams hbody sa sb⟩

/-! ### 3.3 `ixvm.prim.str_eq` (`k = bytesCommonPrefixLen sa sb + 1` ticks) -/

/-- Canonical self-recursive Fir body for `ixvm.prim.str_eq` (params `[0, 1]`). -/
def firCodeStrEq (g : FunId) (cNil cCons cFalse cTrue : CtorInfo) : Code :=
  .case 0
    [ .mk cNil.key
        (.case 1
          [ .mk cNil.key (.bind 2 (.ctor cTrue []) (.ret (.var 2)))
          , .mk cCons.key (.bind 2 (.ctor cFalse []) (.ret (.var 2))) ]
          none)
    , .mk cCons.key
        (.case 1
          [ .mk cNil.key (.bind 2 (.ctor cFalse []) (.ret (.var 2)))
          , .mk cCons.key
              (.bind 2 (.proj 0 cCons.key 0)
                (.bind 3 (.proj 1 cCons.key 0)
                  (.bind 4 (.prim .natBeq [.var 2, .var 3])
                    (.case 4
                      [ .mk cTrue.key
                          (.bind 5 (.proj 0 cCons.key 1)
                            (.bind 6 (.proj 1 cCons.key 1)
                              (.tcall g [.var 5, .var 6])))
                      , .mk cFalse.key
                          (.bind 5 (.ctor cFalse []) (.ret (.var 5))) ]
                      none)))) ]
          none) ]
    none

theorem firRun_strEq {P : Program} {g : FunId} {fd : Fun}
    {cNil cCons cFalse cTrue : CtorInfo} {r0 r1 : IxCC.Fir.Rep}
    (hp : FirBoolPins P cFalse cTrue) (hne : cNil.key ≠ cCons.key)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : fd.body = firCodeStrEq g cNil cCons cFalse cTrue) :
    ∀ (sa sb : List UInt8),
      IxCC.Fir.run P (KernelPrimSpec.bytesCommonPrefixLen sa sb + 1) g
          [firByteList cNil cCons sa, firByteList cNil cCons sb] =
        .ok (firBoolVal cFalse cTrue (Ix.Kernel.primBytesEq sa sb))
  | [], [] => by
    rw [firRun_unfold hfun (by simp [hparams]), hparams, hbody]
    dsimp only [List.map, IxCC.Fir.bindAll, firCodeStrEq]
    rw [firEval_case_byteList_nil (by simp [IxCC.Src.NatMap.get?_insert])]
    rw [firEval_case_byteList_nil (by simp [IxCC.Src.NatMap.get?_insert])]
    rw [firEval_bind_ctor (vs := []) rfl (by simp [hp.trueArity])]
    exact firEval_ret_var (by simp [IxCC.Src.NatMap.get?_insert_self, Ix.Kernel.primBytesEq, Ix.Kernel.uint8ListEq, firBoolVal])
  | [], _ :: _ => by
    rw [firRun_unfold hfun (by simp [hparams]), hparams, hbody]
    dsimp only [List.map, IxCC.Fir.bindAll, firCodeStrEq]
    rw [firEval_case_byteList_nil (by simp [IxCC.Src.NatMap.get?_insert])]
    rw [firEval_case_byteList_cons hne (by simp [IxCC.Src.NatMap.get?_insert, firByteList]; rfl)]
    rw [firEval_bind_ctor (vs := []) rfl (by simp [hp.falseArity])]
    exact firEval_ret_var (by simp [IxCC.Src.NatMap.get?_insert_self, Ix.Kernel.primBytesEq, Ix.Kernel.uint8ListEq, firBoolVal])
  | _ :: _, [] => by
    rw [firRun_unfold hfun (by simp [hparams]), hparams, hbody]
    dsimp only [List.map, IxCC.Fir.bindAll, firCodeStrEq]
    rw [firEval_case_byteList_cons hne (by simp [IxCC.Src.NatMap.get?_insert, firByteList]; rfl)]
    rw [firEval_case_byteList_nil (by simp [IxCC.Src.NatMap.get?_insert])]
    rw [firEval_bind_ctor (vs := []) rfl (by simp [hp.falseArity])]
    exact firEval_ret_var (by simp [IxCC.Src.NatMap.get?_insert_self, Ix.Kernel.primBytesEq, Ix.Kernel.uint8ListEq, firBoolVal])
  | a :: as, b :: bs => by
    unfold KernelPrimSpec.bytesCommonPrefixLen
    by_cases hab : a = b
    · subst hab
      have ih := firRun_strEq hp hne hfun hparams hbody as bs
      simp only [↓reduceIte]
      rw [firRun_unfold hfun (by simp [hparams]), hparams, hbody]
      dsimp only [List.map, IxCC.Fir.bindAll, firCodeStrEq]
      rw [firEval_case_byteList_cons hne (by simp [IxCC.Src.NatMap.get?_insert, firByteList]; rfl)]
      rw [firEval_case_byteList_cons hne (by simp [IxCC.Src.NatMap.get?_insert, firByteList]; rfl)]
      rw [firEval_bind_proj2_0 (v0 := .lit (.nat a.toNat)) (v1 := firByteList cNil cCons as)
            (by simp [IxCC.Src.NatMap.get?_insert, firByteList]) rfl]
      rw [firEval_bind_proj2_0 (v0 := .lit (.nat a.toNat)) (v1 := firByteList cNil cCons bs)
            (by simp [IxCC.Src.NatMap.get?_insert, firByteList]) rfl]
      rw [firEval_bind_prim (evalRhs_natBeq hp (m := a.toNat) (n := a.toNat)
            (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert])
            (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]))]
      rw [firEval_case_bool (b := Nat.beq a.toNat a.toNat) hp (by simp [IxCC.Src.NatMap.get?_insert_self])]
      have hbeq : Nat.beq a.toNat a.toNat = true := Nat.beq_refl _
      simp only [hbeq, ↓reduceIte]
      rw [firEval_bind_proj2_1 (v0 := .lit (.nat a.toNat)) (v1 := firByteList cNil cCons as)
            (by simp [IxCC.Src.NatMap.get?_insert, firByteList]) rfl]
      rw [firEval_bind_proj2_1 (v0 := .lit (.nat a.toNat)) (v1 := firByteList cNil cCons bs)
            (by simp [IxCC.Src.NatMap.get?_insert, firByteList]) rfl]
      rw [firEval_tcall (vs := [firByteList cNil cCons as, firByteList cNil cCons bs])
            (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert])]
      simpa [Ix.Kernel.primBytesEq, Ix.Kernel.uint8ListEq, hbeq] using ih
    · simp only [hab, ↓reduceIte]
      rw [firRun_unfold hfun (by simp [hparams]), hparams, hbody]
      dsimp only [List.map, IxCC.Fir.bindAll, firCodeStrEq]
      rw [firEval_case_byteList_cons hne (by simp [IxCC.Src.NatMap.get?_insert, firByteList]; rfl)]
      rw [firEval_case_byteList_cons hne (by simp [IxCC.Src.NatMap.get?_insert, firByteList]; rfl)]
      rw [firEval_bind_proj2_0 (v0 := .lit (.nat a.toNat)) (v1 := firByteList cNil cCons as)
            (by simp [IxCC.Src.NatMap.get?_insert, firByteList]) rfl]
      rw [firEval_bind_proj2_0 (v0 := .lit (.nat b.toNat)) (v1 := firByteList cNil cCons bs)
            (by simp [IxCC.Src.NatMap.get?_insert, firByteList]) rfl]
      rw [firEval_bind_prim (evalRhs_natBeq hp (m := a.toNat) (n := b.toNat)
            (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert])
            (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]))]
      rw [firEval_case_bool (b := Nat.beq a.toNat b.toNat) hp (by simp [IxCC.Src.NatMap.get?_insert_self])]
      have hneNat : a.toNat ≠ b.toNat := fun h => hab (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
      have hbeq : Nat.beq a.toNat b.toNat = false := by
        cases h : Nat.beq a.toNat b.toNat with
        | false => rfl
        | true => exact absurd (Nat.eq_of_beq_eq_true h) hneNat
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      rw [firEval_bind_ctor (vs := []) rfl (by simp [hp.falseArity])]
      exact firEval_ret_var
        (by simp [IxCC.Src.NatMap.get?_insert_self, Ix.Kernel.primBytesEq, Ix.Kernel.uint8ListEq, hbeq, firBoolVal])

/-- **Zero-`hBody` Concrete `CertifiedBindingEntry` for `ixvm.prim.str_eq`
(exact `k = bytesCommonPrefixLen sa sb + 1` ticks).** -/
def concreteEntry_strEq {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {fd : Fun} {aNm bNm : String}
    {slope slack maxDepth : Nat} {rStream rOut : BigRep}
    {cNil cCons cFalse cTrue : CtorInfo} {r0 r1 : IxCC.Fir.Rep}
    (hp : FirBoolPins P cFalse cTrue) (hne : cNil.key ≠ cCons.key)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0), (1, r1)])
    (hbody : fd.body = firCodeStrEq g cNil cCons cFalse cTrue)
    (fc : Gadgets.FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (sA : ByteStreamBigAdapter (F := F) P cert plan s.world rStream)
    (hsA : FirByteStreamAdapterMatches sA cNil cCons)
    (bOut : BoolBigOutAdapter (F := F) P cert plan s.world rOut)
    (hbOut : FirBoolOutMatches bOut cFalse cTrue false)
    (hab : aNm ≠ bNm)
    (hwf : WorldHasFn s.world (qualified (funName g)) [aNm, bNm]
      (bOut.wrapExpr (.call "KernelPrim::bytestream_eq" (some []) [sA.unwrapExpr aNm, sA.unwrapExpr bNm])))
    (hParam : ∀ fd', P.fun? g = some fd' → paramBigReps cert plan (bigFast P cert) g fd' = [rStream, rStream])
    (hRet : retBigRep cert plan (bigFast P cert) g = rOut) :
    CertifiedBindingEntry P cert plan s slope slack maxDepth .primStrEq :=
  CertifiedBindingEntry.ofStrEq fc hchk sA bOut hab hwf hParam hRet
    fun d' vA vB sa sb hsa hsb hpref =>
      ⟨KernelPrimSpec.bytesCommonPrefixLen sa sb + 1,
       by have h1 : KernelPrimSpec.bytesCommonPrefixLen sa sb + 1 ≤ d' + 1 := Nat.add_le_add_right hpref 1
          have h2 : d' + 1 ≤ (slope + 1) * (d' + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos slope)
          omega,
       by rw [hsA.1 vA sa hsa, hsA.1 vB sb hsb, hbOut]
          simpa using firRun_strEq hp hne hfun hparams hbody sa sb⟩

/-! ### 3.4 `ixvm.prim.str_last_char` (`k = cs.length + 1` ticks on valid UTF-8) -/

/-- Exact number of UTF-8 decoder iterations taken by `Ix.Kernel.primUtf8LastGo` on `bs`. -/
def utf8DecodeSteps : List UInt8 → Nat
  | [] => 0
  | b0 :: rest =>
    let n0 := b0.toNat
    if Nat.blt n0 128 then utf8DecodeSteps rest + 1
    else if Nat.blt n0 224 then
      match rest with
      | _ :: rest1 => utf8DecodeSteps rest1 + 1
      | [] => 0
    else if Nat.blt n0 240 then
      match rest with
      | _ :: _ :: rest2 => utf8DecodeSteps rest2 + 1
      | _ => 0
    else
      match rest with
      | _ :: _ :: _ :: rest3 => utf8DecodeSteps rest3 + 1
      | _ => 0

private theorem natBlt_true_of_lt {a b : Nat} (h : a < b) : Nat.blt a b = true := by
  rw [Nat.blt_eq]; exact h

private theorem natBlt_false_of_le {a b : Nat} (h : b ≤ a) : Nat.blt a b = false := by
  cases hlt : Nat.blt a b with
  | false => rfl
  | true => exfalso; have := Nat.blt_eq.mp hlt; omega

private theorem utf8DecodeSteps_char_step (c : Char) (rest : List UInt8) :
    utf8DecodeSteps (String.utf8EncodeChar c ++ rest) = utf8DecodeSteps rest + 1 := by
  have heq : String.utf8EncodeChar c =
      if c.toNat ≤ 127 then [UInt8.ofNat c.toNat]
      else if c.toNat ≤ 2047 then
        [UInt8.ofNat (c.toNat / 64 % 32 + 192), UInt8.ofNat (c.toNat % 64 + 128)]
      else if c.toNat ≤ 65535 then
        [UInt8.ofNat (c.toNat / 4096 % 16 + 224), UInt8.ofNat (c.toNat / 64 % 64 + 128),
         UInt8.ofNat (c.toNat % 64 + 128)]
      else
        [UInt8.ofNat (c.toNat / 262144 % 8 + 240), UInt8.ofNat (c.toNat / 4096 % 64 + 128),
         UInt8.ofNat (c.toNat / 64 % 64 + 128), UInt8.ofNat (c.toNat % 64 + 128)] := rfl
  rw [heq]
  by_cases h1 : c.toNat ≤ 127
  · simp only [h1, ↓reduceIte, List.cons_append, List.nil_append]
    conv => lhs; unfold utf8DecodeSteps
    have hb0 : (UInt8.ofNat c.toNat).toNat = c.toNat := uint8_ofNat_toNat_of_lt (by omega)
    have hlt : Nat.blt c.toNat 128 = true := natBlt_true_of_lt (by omega)
    dsimp only; rw [hb0, hlt]; rfl
  · simp only [h1, ↓reduceIte]
    by_cases h2 : c.toNat ≤ 2047
    · simp only [h2, ↓reduceIte, List.cons_append, List.nil_append]
      conv => lhs; unfold utf8DecodeSteps
      have hb0 : (UInt8.ofNat (c.toNat / 64 % 32 + 192)).toNat = c.toNat / 64 % 32 + 192 :=
        uint8_ofNat_toNat_of_lt (by omega)
      have h128 : Nat.blt (c.toNat / 64 % 32 + 192) 128 = false := natBlt_false_of_le (by omega)
      have h224 : Nat.blt (c.toNat / 64 % 32 + 192) 224 = true := natBlt_true_of_lt (by omega)
      dsimp only; rw [hb0, h128, h224]; rfl
    · simp only [h2, ↓reduceIte]
      by_cases h3 : c.toNat ≤ 65535
      · simp only [h3, ↓reduceIte, List.cons_append, List.nil_append]
        conv => lhs; unfold utf8DecodeSteps
        have hb0 : (UInt8.ofNat (c.toNat / 4096 % 16 + 224)).toNat = c.toNat / 4096 % 16 + 224 :=
          uint8_ofNat_toNat_of_lt (by omega)
        have h128 : Nat.blt (c.toNat / 4096 % 16 + 224) 128 = false := natBlt_false_of_le (by omega)
        have h224 : Nat.blt (c.toNat / 4096 % 16 + 224) 224 = false := natBlt_false_of_le (by omega)
        have h240 : Nat.blt (c.toNat / 4096 % 16 + 224) 240 = true := natBlt_true_of_lt (by omega)
        dsimp only; rw [hb0, h128, h224, h240]; rfl
      · simp only [h3, ↓reduceIte, List.cons_append, List.nil_append]
        conv => lhs; unfold utf8DecodeSteps
        have hb0 : (UInt8.ofNat (c.toNat / 262144 % 8 + 240)).toNat = c.toNat / 262144 % 8 + 240 :=
          uint8_ofNat_toNat_of_lt (by omega)
        have h128 : Nat.blt (c.toNat / 262144 % 8 + 240) 128 = false := natBlt_false_of_le (by omega)
        have h224 : Nat.blt (c.toNat / 262144 % 8 + 240) 224 = false := natBlt_false_of_le (by omega)
        have h240 : Nat.blt (c.toNat / 262144 % 8 + 240) 240 = false := natBlt_false_of_le (by omega)
        dsimp only; rw [hb0, h128, h224, h240]; rfl

theorem utf8DecodeSteps_flatMap : ∀ cs : List Char,
    utf8DecodeSteps (cs.flatMap String.utf8EncodeChar) = cs.length
  | [] => rfl
  | c :: cs => by
    rw [List.flatMap_cons, utf8DecodeSteps_char_step, utf8DecodeSteps_flatMap cs, List.length_cons]

/-- Recursive join-point loop body (`j = 0`, params `[1, 2]` = `(prev, bs)`) implementing
`Ix.Kernel.primUtf8LastGo` in exact `utf8DecodeSteps bs` ticks. -/
def firCodeStrLastCharLoop (cNil cCons cFalse cTrue : CtorInfo) : Code :=
  .case 2
    [ .mk cNil.key (.ret (.var 1))
    , .mk cCons.key
        (.bind 3 (.proj 2 cCons.key 0)
          (.bind 4 (.proj 2 cCons.key 1)
            (.bind 5 (.prim .natBlt [.var 3, .lit (.nat 128)])
              (.case 5
                [ .mk cTrue.key (.jmp 0 [.var 3, .var 4])
                , .mk cFalse.key
                    (.bind 6 (.prim .natBlt [.var 3, .lit (.nat 224)])
                      (.case 6
                        [ .mk cTrue.key
                            (.case 4
                              [ .mk cNil.key (.ret (.var 1))
                              , .mk cCons.key
                                  (.bind 7 (.proj 4 cCons.key 0)
                                    (.bind 8 (.proj 4 cCons.key 1)
                                      (.bind 9 (.prim .natSub [.var 3, .lit (.nat 192)])
                                        (.bind 10 (.prim .natMul [.var 9, .lit (.nat 64)])
                                          (.bind 11 (.prim .natSub [.var 7, .lit (.nat 128)])
                                            (.bind 12 (.prim .natAdd [.var 10, .var 11])
                                              (.jmp 0 [.var 12, .var 8]))))))) ]
                              none)
                        , .mk cFalse.key
                            (.bind 7 (.prim .natBlt [.var 3, .lit (.nat 240)])
                              (.case 7
                                [ .mk cTrue.key
                                    (.case 4
                                      [ .mk cNil.key (.ret (.var 1))
                                      , .mk cCons.key
                                          (.bind 8 (.proj 4 cCons.key 0)
                                            (.bind 9 (.proj 4 cCons.key 1)
                                              (.case 9
                                                [ .mk cNil.key (.ret (.var 1))
                                                , .mk cCons.key
                                                    (.bind 10 (.proj 9 cCons.key 0)
                                                      (.bind 11 (.proj 9 cCons.key 1)
                                                        (.bind 12 (.prim .natSub [.var 3, .lit (.nat 224)])
                                                          (.bind 13 (.prim .natMul [.var 12, .lit (.nat 4096)])
                                                            (.bind 14 (.prim .natSub [.var 8, .lit (.nat 128)])
                                                              (.bind 15 (.prim .natMul [.var 14, .lit (.nat 64)])
                                                                (.bind 16 (.prim .natAdd [.var 13, .var 15])
                                                                  (.bind 17 (.prim .natSub [.var 10, .lit (.nat 128)])
                                                                    (.bind 18 (.prim .natAdd [.var 16, .var 17])
                                                                      (.jmp 0 [.var 18, .var 11])))))))))) ]
                                                none))) ]
                                      none)
                                , .mk cFalse.key
                                    (.case 4
                                      [ .mk cNil.key (.ret (.var 1))
                                      , .mk cCons.key
                                          (.bind 8 (.proj 4 cCons.key 0)
                                            (.bind 9 (.proj 4 cCons.key 1)
                                              (.case 9
                                                [ .mk cNil.key (.ret (.var 1))
                                                , .mk cCons.key
                                                    (.bind 10 (.proj 9 cCons.key 0)
                                                      (.bind 11 (.proj 9 cCons.key 1)
                                                        (.case 11
                                                          [ .mk cNil.key (.ret (.var 1))
                                                          , .mk cCons.key
                                                              (.bind 12 (.proj 11 cCons.key 0)
                                                                (.bind 13 (.proj 11 cCons.key 1)
                                                                  (.bind 14 (.prim .natSub [.var 3, .lit (.nat 240)])
                                                                    (.bind 15 (.prim .natMul [.var 14, .lit (.nat 262144)])
                                                                      (.bind 16 (.prim .natSub [.var 8, .lit (.nat 128)])
                                                                        (.bind 17 (.prim .natMul [.var 16, .lit (.nat 4096)])
                                                                          (.bind 18 (.prim .natAdd [.var 15, .var 17])
                                                                            (.bind 19 (.prim .natSub [.var 10, .lit (.nat 128)])
                                                                              (.bind 20 (.prim .natMul [.var 19, .lit (.nat 64)])
                                                                                (.bind 21 (.prim .natAdd [.var 18, .var 20])
                                                                                  (.bind 22 (.prim .natSub [.var 12, .lit (.nat 128)])
                                                                                    (.bind 23 (.prim .natAdd [.var 21, .var 22])
                                                                                      (.jmp 0 [.var 23, .var 13]))))))))))))) ]
                                                          none))) ]
                                                none))) ]
                                      none) ]
                                none)) ]
                        none)) ]
                none)))) ]
    none

/-- Canonical Fir body for `ixvm.prim.str_last_char` (param `[0]`, single recursive `.jp`). -/
def firCodeStrLastChar (cNil cCons cFalse cTrue : CtorInfo) : Code :=
  .jp 0 [1, 2] true (firCodeStrLastCharLoop cNil cCons cFalse cTrue)
    (.jmp 0 [.lit (.nat 65), .var 0])

private theorem firEval_strLastCharLoop {P : Program} {ρj : Env} {restJ : List IxCC.Fir.JEntry}
    {cNil cCons cFalse cTrue : CtorInfo}
    (hp : FirBoolPins P cFalse cTrue) (hne : cNil.key ≠ cCons.key) :
    ∀ (n : Nat) (bs : List UInt8), bs.length ≤ n → ∀ prev : Nat,
      IxCC.Fir.eval P (utf8DecodeSteps bs)
          (IxCC.Fir.bindAll ρj [1, 2] [.lit (.nat prev), firByteList cNil cCons bs])
          ({ id := 0, charged := true, env := ρj, params := [1, 2],
             body := firCodeStrLastCharLoop cNil cCons cFalse cTrue, isRec := true } :: restJ)
          (firCodeStrLastCharLoop cNil cCons cFalse cTrue) =
        .ok (.lit (.nat (Ix.Kernel.primUtf8LastGo prev bs)))
  | 0, bs, hlen, prev => by
    cases bs with
    | nil =>
      dsimp only [IxCC.Fir.bindAll, firCodeStrLastCharLoop]
      rw [firEval_case_byteList_nil (by simp [IxCC.Src.NatMap.get?_insert_self])]
      exact firEval_ret_var (by simp [IxCC.Src.NatMap.get?_insert, Ix.Kernel.primUtf8LastGo])
    | cons _ _ => simp at hlen
  | n + 1, bs, hlen, prev => by
    cases bs with
    | nil =>
      dsimp only [IxCC.Fir.bindAll, firCodeStrLastCharLoop]
      rw [firEval_case_byteList_nil (by simp [IxCC.Src.NatMap.get?_insert_self])]
      exact firEval_ret_var (by simp [IxCC.Src.NatMap.get?_insert, Ix.Kernel.primUtf8LastGo])
    | cons b0 rest =>
      dsimp only [IxCC.Fir.bindAll]
      conv => lhs; arg 5; unfold firCodeStrLastCharLoop
      rw [firEval_case_byteList_cons hne (by simp [IxCC.Src.NatMap.get?_insert_self, firByteList]; rfl)]
      rw [firEval_bind_proj2_0 (v0 := .lit (.nat b0.toNat)) (v1 := firByteList cNil cCons rest)
            (by simp [IxCC.Src.NatMap.get?_insert, firByteList]) rfl]
      rw [firEval_bind_proj2_1 (v0 := .lit (.nat b0.toNat)) (v1 := firByteList cNil cCons rest)
            (by simp [IxCC.Src.NatMap.get?_insert, firByteList]) rfl]
      rw [firEval_bind_prim (evalRhs_natBlt hp (m := b0.toNat) (n := 128)
            (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
      rw [firEval_case_bool (b := Nat.blt b0.toNat 128) hp (by simp [IxCC.Src.NatMap.get?_insert_self])]
      unfold utf8DecodeSteps Ix.Kernel.primUtf8LastGo
      cases h128 : Nat.blt b0.toNat 128 with
      | true =>
        simp only [h128, ↓reduceIte]
        rw [firEval_jmp_head_rec_charged (vs := [.lit (.nat b0.toNat), firByteList cNil cCons rest])
              (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl]
        exact firEval_strLastCharLoop hp hne n rest (by simp at hlen; omega) b0.toNat
      | false =>
        simp only [h128, Bool.false_eq_true, ↓reduceIte]
        rw [firEval_bind_prim (evalRhs_natBlt hp (m := b0.toNat) (n := 224)
              (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
        rw [firEval_case_bool (b := Nat.blt b0.toNat 224) hp (by simp [IxCC.Src.NatMap.get?_insert_self])]
        cases h224 : Nat.blt b0.toNat 224 with
        | true =>
          simp only [↓reduceIte]
          rw [firEval_case_byteList rest hne (by simp [IxCC.Src.NatMap.get?_insert])]
          cases rest with
          | nil =>
            exact firEval_ret_var (by simp [IxCC.Src.NatMap.get?_insert])
          | cons b1 rest1 =>
            rw [firEval_bind_proj2_0 (v0 := .lit (.nat b1.toNat)) (v1 := firByteList cNil cCons rest1)
                  (by simp [IxCC.Src.NatMap.get?_insert, firByteList]) rfl]
            rw [firEval_bind_proj2_1 (v0 := .lit (.nat b1.toNat)) (v1 := firByteList cNil cCons rest1)
                  (by simp [IxCC.Src.NatMap.get?_insert, firByteList]) rfl]
            rw [firEval_bind_prim (evalRhs_natSub (m := b0.toNat) (n := 192)
                  (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
            rw [firEval_bind_prim (evalRhs_natMul (m := b0.toNat - 192) (n := 64)
                  (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
            rw [firEval_bind_prim (evalRhs_natSub (m := b1.toNat) (n := 128)
                  (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
            rw [firEval_bind_prim (evalRhs_natAdd (m := (b0.toNat - 192) * 64) (n := b1.toNat - 128)
                  (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert])
                  (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]))]
            rw [firEval_jmp_head_rec_charged
                  (vs := [.lit (.nat ((b0.toNat - 192) * 64 + (b1.toNat - 128))), firByteList cNil cCons rest1])
                  (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl]
            exact firEval_strLastCharLoop hp hne n rest1 (by simp at hlen; omega) _
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [firEval_bind_prim (evalRhs_natBlt hp (m := b0.toNat) (n := 240)
                (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
          rw [firEval_case_bool (b := Nat.blt b0.toNat 240) hp (by simp [IxCC.Src.NatMap.get?_insert_self])]
          cases h240 : Nat.blt b0.toNat 240 with
          | true =>
            simp only [↓reduceIte]
            rw [firEval_case_byteList rest hne (by simp [IxCC.Src.NatMap.get?_insert])]
            cases rest with
            | nil =>
              exact firEval_ret_var (by simp [IxCC.Src.NatMap.get?_insert])
            | cons b1 rest1 =>
              rw [firEval_bind_proj2_0 (v0 := .lit (.nat b1.toNat)) (v1 := firByteList cNil cCons rest1)
                    (by simp [IxCC.Src.NatMap.get?_insert, firByteList]) rfl]
              rw [firEval_bind_proj2_1 (v0 := .lit (.nat b1.toNat)) (v1 := firByteList cNil cCons rest1)
                    (by simp [IxCC.Src.NatMap.get?_insert, firByteList]) rfl]
              rw [firEval_case_byteList rest1 hne (by simp [IxCC.Src.NatMap.get?_insert])]
              cases rest1 with
              | nil =>
                exact firEval_ret_var (by simp [IxCC.Src.NatMap.get?_insert])
              | cons b2 rest2 =>
                rw [firEval_bind_proj2_0 (v0 := .lit (.nat b2.toNat)) (v1 := firByteList cNil cCons rest2)
                      (by simp [IxCC.Src.NatMap.get?_insert, firByteList]) rfl]
                rw [firEval_bind_proj2_1 (v0 := .lit (.nat b2.toNat)) (v1 := firByteList cNil cCons rest2)
                      (by simp [IxCC.Src.NatMap.get?_insert, firByteList]) rfl]
                rw [firEval_bind_prim (evalRhs_natSub (m := b0.toNat) (n := 224)
                      (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
                rw [firEval_bind_prim (evalRhs_natMul (m := b0.toNat - 224) (n := 4096)
                      (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
                rw [firEval_bind_prim (evalRhs_natSub (m := b1.toNat) (n := 128)
                      (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
                rw [firEval_bind_prim (evalRhs_natMul (m := b1.toNat - 128) (n := 64)
                      (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
                rw [firEval_bind_prim (evalRhs_natAdd (m := (b0.toNat - 224) * 4096) (n := (b1.toNat - 128) * 64)
                      (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert])
                      (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]))]
                rw [firEval_bind_prim (evalRhs_natSub (m := b2.toNat) (n := 128)
                      (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
                rw [firEval_bind_prim (evalRhs_natAdd
                      (m := (b0.toNat - 224) * 4096 + (b1.toNat - 128) * 64) (n := b2.toNat - 128)
                      (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert])
                      (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]))]
                rw [firEval_jmp_head_rec_charged
                      (vs := [.lit (.nat ((b0.toNat - 224) * 4096 + (b1.toNat - 128) * 64 + (b2.toNat - 128))),
                              firByteList cNil cCons rest2])
                      (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl]
                exact firEval_strLastCharLoop hp hne n rest2 (by simp at hlen; omega) _
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [firEval_case_byteList rest hne (by simp [IxCC.Src.NatMap.get?_insert])]
            cases rest with
            | nil =>
              exact firEval_ret_var (by simp [IxCC.Src.NatMap.get?_insert])
            | cons b1 rest1 =>
              rw [firEval_bind_proj2_0 (v0 := .lit (.nat b1.toNat)) (v1 := firByteList cNil cCons rest1)
                    (by simp [IxCC.Src.NatMap.get?_insert, firByteList]) rfl]
              rw [firEval_bind_proj2_1 (v0 := .lit (.nat b1.toNat)) (v1 := firByteList cNil cCons rest1)
                    (by simp [IxCC.Src.NatMap.get?_insert, firByteList]) rfl]
              rw [firEval_case_byteList rest1 hne (by simp [IxCC.Src.NatMap.get?_insert])]
              cases rest1 with
              | nil =>
                exact firEval_ret_var (by simp [IxCC.Src.NatMap.get?_insert])
              | cons b2 rest2 =>
                rw [firEval_bind_proj2_0 (v0 := .lit (.nat b2.toNat)) (v1 := firByteList cNil cCons rest2)
                      (by simp [IxCC.Src.NatMap.get?_insert, firByteList]) rfl]
                rw [firEval_bind_proj2_1 (v0 := .lit (.nat b2.toNat)) (v1 := firByteList cNil cCons rest2)
                      (by simp [IxCC.Src.NatMap.get?_insert, firByteList]) rfl]
                rw [firEval_case_byteList rest2 hne (by simp [IxCC.Src.NatMap.get?_insert])]
                cases rest2 with
                | nil =>
                  exact firEval_ret_var (by simp [IxCC.Src.NatMap.get?_insert])
                | cons b3 rest3 =>
                  rw [firEval_bind_proj2_0 (v0 := .lit (.nat b3.toNat)) (v1 := firByteList cNil cCons rest3)
                        (by simp [IxCC.Src.NatMap.get?_insert, firByteList]) rfl]
                  rw [firEval_bind_proj2_1 (v0 := .lit (.nat b3.toNat)) (v1 := firByteList cNil cCons rest3)
                        (by simp [IxCC.Src.NatMap.get?_insert, firByteList]) rfl]
                  rw [firEval_bind_prim (evalRhs_natSub (m := b0.toNat) (n := 240)
                        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
                  rw [firEval_bind_prim (evalRhs_natMul (m := b0.toNat - 240) (n := 262144)
                        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
                  rw [firEval_bind_prim (evalRhs_natSub (m := b1.toNat) (n := 128)
                        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
                  rw [firEval_bind_prim (evalRhs_natMul (m := b1.toNat - 128) (n := 4096)
                        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
                  rw [firEval_bind_prim (evalRhs_natAdd (m := (b0.toNat - 240) * 262144) (n := (b1.toNat - 128) * 4096)
                        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert])
                        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]))]
                  rw [firEval_bind_prim (evalRhs_natSub (m := b2.toNat) (n := 128)
                        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
                  rw [firEval_bind_prim (evalRhs_natMul (m := b2.toNat - 128) (n := 64)
                        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
                  rw [firEval_bind_prim (evalRhs_natAdd
                        (m := (b0.toNat - 240) * 262144 + (b1.toNat - 128) * 4096)
                        (n := (b2.toNat - 128) * 64)
                        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert])
                        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]))]
                  rw [firEval_bind_prim (evalRhs_natSub (m := b3.toNat) (n := 128)
                        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)]
                  rw [firEval_bind_prim (evalRhs_natAdd
                        (m := (b0.toNat - 240) * 262144 + (b1.toNat - 128) * 4096 + (b2.toNat - 128) * 64)
                        (n := b3.toNat - 128)
                        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert])
                        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]))]
                  rw [firEval_jmp_head_rec_charged
                        (vs := [.lit (.nat ((b0.toNat - 240) * 262144 + (b1.toNat - 128) * 4096 +
                                (b2.toNat - 128) * 64 + (b3.toNat - 128))),
                                firByteList cNil cCons rest3])
                        (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl]
                  exact firEval_strLastCharLoop hp hne n rest3 (by simp at hlen; omega) _

theorem firRun_strLastChar {P : Program} {g : FunId} {fd : Fun}
    {cNil cCons cFalse cTrue : CtorInfo} {r0 : IxCC.Fir.Rep}
    (hp : FirBoolPins P cFalse cTrue) (hne : cNil.key ≠ cCons.key)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0)])
    (hbody : fd.body = firCodeStrLastChar cNil cCons cFalse cTrue)
    (bs : List UInt8) :
    IxCC.Fir.run P (utf8DecodeSteps bs + 1) g [firByteList cNil cCons bs] =
      .ok (.lit (.nat (Ix.Kernel.primUtf8LastChar bs))) := by
  rw [firRun_unfold hfun (by simp [hparams]), hparams, hbody]
  dsimp only [List.map, IxCC.Fir.bindAll, firCodeStrLastChar]
  rw [firEval_jp_rec]
  rw [firEval_jmp_head_rec_uncharged (vs := [.lit (.nat 65), firByteList cNil cCons bs])
        (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert_self]) rfl]
  exact firEval_strLastCharLoop hp hne bs.length bs (Nat.le_refl _) 65

/-- **Zero-`hBody` Concrete `CertifiedBindingEntry` for `ixvm.prim.str_last_char`
(`.base (.nat bOut)` output, exact `k = cs.length + 1` ticks on valid UTF-8).** -/
def concreteEntry_strLastChar {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {fd : Fun} {aNm : String}
    {slope slack maxDepth bOut : Nat} {rStream : BigRep}
    {cNil cCons cFalse cTrue : CtorInfo} {r0 : IxCC.Fir.Rep}
    (hp : FirBoolPins P cFalse cTrue) (hne : cNil.key ≠ cCons.key)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0)])
    (hbody : fd.body = firCodeStrLastChar cNil cCons cFalse cTrue)
    (fc : Gadgets.FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (sA : ByteStreamBigAdapter (F := F) P cert plan s.world rStream)
    (hsA : FirByteStreamAdapterMatches sA cNil cCons)
    (hbOut : 1114112 ≤ bOut)
    (hwf : WorldHasFn s.world (qualified (funName g)) [aNm]
      (.call "KernelPrim::utf8_last_codepoint" (some []) [sA.unwrapExpr aNm]))
    (hParam : ∀ fd', P.fun? g = some fd' → paramBigReps cert plan (bigFast P cert) g fd' = [rStream])
    (hRet : retBigRep cert plan (bigFast P cert) g = .base (.nat bOut)) :
    CertifiedBindingEntry P cert plan s slope slack maxDepth .primStrLastChar :=
  CertifiedBindingEntry.ofStrLastChar fc hchk sA hbOut hwf hParam hRet
    fun d' vA bs hbs ⟨cs, hflat, hcsLen, _⟩ =>
      ⟨utf8DecodeSteps bs + 1,
       by have hsteps : utf8DecodeSteps bs = cs.length := hflat ▸ utf8DecodeSteps_flatMap cs
          have h1 : utf8DecodeSteps bs + 1 ≤ d' + 1 := by omega
          have h2 : d' + 1 ≤ (slope + 1) * (d' + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos slope)
          omega,
       by rw [hsA.1 vA bs hbs]; exact firRun_strLastChar hp hne hfun hparams hbody bs⟩

/-- **Zero-`hBody` Concrete `CertifiedBindingEntry` for `ixvm.prim.str_last_char`
(`.bigNat` output, exact `k = cs.length + 1` ticks on valid UTF-8).** -/
def concreteEntry_strLastCharBigNat {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {fd : Fun} {aNm : String}
    {slope slack maxDepth : Nat} {rStream : BigRep}
    {cNil cCons cFalse cTrue : CtorInfo} {r0 : IxCC.Fir.Rep}
    (hp : FirBoolPins P cFalse cTrue) (hne : cNil.key ≠ cCons.key)
    (hfun : P.fun? g = some fd)
    (hparams : fd.params = [(0, r0)])
    (hbody : fd.body = firCodeStrLastChar cNil cCons cFalse cTrue)
    (fc : Gadgets.FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (sA : ByteStreamBigAdapter (F := F) P cert plan s.world rStream)
    (hsA : FirByteStreamAdapterMatches sA cNil cCons)
    (hwf : WorldHasFn s.world (qualified (funName g)) [aNm]
      (.call "KernelPrim::klimbs_of_field" (some [])
        [.call "KernelPrim::utf8_last_codepoint" (some []) [sA.unwrapExpr aNm]]))
    (hParam : ∀ fd', P.fun? g = some fd' → paramBigReps cert plan (bigFast P cert) g fd' = [rStream])
    (hRet : retBigRep cert plan (bigFast P cert) g = .bigNat) :
    CertifiedBindingEntry P cert plan s slope slack maxDepth .primStrLastChar :=
  CertifiedBindingEntry.ofStrLastCharBigNat fc hchk sA hwf hParam hRet
    fun d' vA bs hbs ⟨cs, hflat, hcsLen, _⟩ =>
      ⟨utf8DecodeSteps bs + 1,
       by have hsteps : utf8DecodeSteps bs = cs.length := hflat ▸ utf8DecodeSteps_flatMap cs
          have h1 : utf8DecodeSteps bs + 1 ≤ d' + 1 := by omega
          have h2 : d' + 1 ≤ (slope + 1) * (d' + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos slope)
          omega,
       by rw [hsA.1 vA bs hbs]; exact firRun_strLastChar hp hne hfun hparams hbody bs⟩

end ConcreteRecursiveStrBindings

/-! ## Section 4: `FrontFir`-Clocked `Blake3Linear` → `CertifiedBindingEntry` Bridges (4/4 BLAKE3 Bindings)

Connects `BoundLink.body_spec_of_front_fir_clocked` (`IxCC.Recheck.runFir` forward simulation from
`IxCC.Src.run`) with `IxCCAiur.IxVM.Blake3Linear`'s proved linear call-depth bounds:
- `blake3.hash` (`blake3LinearByteList`): `k ≤ (0 + 1) * (d' + 1) + 137`
- `blake3.hash_words` (`blake3LinearByteListWords`): `k ≤ (0 + 1) * (d' + 1) + 136`
- `blake3.hash_leaf33`: `k ≤ 137` (`d' = 0`, 33 bytes)
- `blake3.hash_node65`: `k ≤ 138` (`d' = 1`, 65 bytes)

Together with Sections 2 and 3 (19/19 `ixvm.prim.*` and `ixvm.bytes.*`), this provides concrete
entry builders for ALL **23 / 23** allowlisted bindings in `CertifiedBindings23Cert`. -/

section ConcreteBlake3FrontFirBridges

variable {F : Type} [Field F] [DecidableEq F]

private theorem byteListLen_ofUInt8List_local :
    ∀ (bs : List UInt8),
      IxCCAiur.IxVM.Wire.byteListLen (IxCCAiur.IxVM.Wire.byteListOfUInt8List bs) = bs.length
  | [] => rfl
  | _ :: rest => by
    simp only [IxCCAiur.IxVM.Wire.byteListOfUInt8List, IxCCAiur.IxVM.Wire.byteListLen,
      List.length_cons, byteListLen_ofUInt8List_local rest]

private theorem byteListToUInt8List_ofUInt8List_local :
    ∀ (bs : List UInt8),
      IxCCAiur.IxVM.Wire.byteListToUInt8List (IxCCAiur.IxVM.Wire.byteListOfUInt8List bs) = bs
  | [] => rfl
  | b :: rest => by
    simp only [IxCCAiur.IxVM.Wire.byteListOfUInt8List, IxCCAiur.IxVM.Wire.byteListToUInt8List,
      UInt8.ofNat_toNat, byteListToUInt8List_ofUInt8List_local rest]

private theorem frontFir_run_eq_of_term
    {cfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {f : IxCC.Recheck.FrontFir} (hf : IxCC.Recheck.runFir cfg Psrc c = .ok f)
    {idx : Nat} {addr : IxCC.Ixon.Address} {root : IxCC.Src.CId} {g : FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root))
    (hexp : f.fir.exports[idx]? = some g)
    (args : List Val) (vOut : Val) (kB : Nat)
    (htrans : ∃ (srcArgs : List IxCC.Src.Value) (kSrc : Nat) (vSrc : IxCC.Src.Value),
      IxCC.Recheck.StructuredArgs f srcArgs args ∧
      f.CoveredFO cfg c idx args.length ∧
      (∀ gd, f.anf.global? g = some gd → args.length = gd.ps.length) ∧
      IxCC.Src.run f.src kSrc root srcArgs = .ok vSrc ∧
      (∀ w, (∃ vAnf, IxCC.Fir.Proof.VR f.anf vAnf w) →
        f.srcObs vSrc = IxCC.Fir.obsV w → w = vOut))
    (hTerm : ∃ w, IxCC.Fir.run f.fir kB g args = .ok w) :
    IxCC.Fir.run f.fir kB g args = .ok vOut := by
  obtain ⟨kUnb, hRunUnb⟩ := BoundLink.body_spec_of_front_fir_obs hf hsrc hexp
    (firSpec := fun vs v => vs = args ∧ v = vOut)
    (fun _ _ ⟨hvs, hv⟩ => by subst hvs; subst hv; exact htrans)
    args vOut ⟨rfl, rfl⟩
  obtain ⟨wB, hRunB⟩ := hTerm
  have hmono := IxCC.Fir.run_mono f.fir g args
  have h1 : IxCC.Fir.run f.fir (Nat.max kB kUnb) g args = .ok wB :=
    (hmono (Nat.le_max_left kB kUnb) (by dsimp only; rw [hRunB]; intro h; cases h)).trans hRunB
  have h2 : IxCC.Fir.run f.fir (Nat.max kB kUnb) g args = .ok vOut :=
    (hmono (Nat.le_max_right kB kUnb) (by dsimp only; rw [hRunUnb]; intro h; cases h)).trans hRunUnb
  rw [h1] at h2; cases h2
  exact hRunB

/-- **Concrete `FrontFir`-Clocked `Blake3Linear` → `CertifiedBindingEntry` for `blake3.hash`:**
combines `BoundLink.body_spec_of_front_fir_obs` + `IxCC.Fir.run_mono` (from verified `IxCC.Recheck.runFir`)
with `Blake3Linear.blake3LinearByteList_firDepth_below_natLimit` (`k ≤ (0 + 1) * (d' + 1) + 137`)
via `CertifiedBindingEntry.ofBlake3HashFromBlake3Linear`.
Only requires `IxCC.Fir.run` termination at `Blake3Linear`'s proved depth (the output equality
`w = firByteList cNil cCons (Blake3.Pure.digest bytes).toList` is discharged from `FrontFir`
forward simulation via `IxCC.Fir.run_mono`!). -/
def concreteEntry_blake3Hash_of_frontFirLinear
    {cfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {f : IxCC.Recheck.FrontFir} (hf : IxCC.Recheck.runFir cfg Psrc c = .ok f)
    {idx : Nat} {addr : IxCC.Ixon.Address} {root : IxCC.Src.CId} {g : FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root))
    (hexp : f.fir.exports[idx]? = some g)
    {cert : ShapeCert} {plan : BigNatPlan} {s : Generic.Source F} {argNm : String}
    {slope slack maxDepth : Nat} {rIn : Rep} {dOut idxNil idxCons : Nat}
    {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (hSlack : 137 ≤ slack) (hMax : maxDepth ≤ natLimit)
    (fc : TypedGadgets.FieldCompatible64 F) (hchk : checkBlake3World s = true)
    (hslots : BigSlotBridge (F := F) f.fir cert plan g)
    (sIn : StreamInBridge f.fir cert s.world rIn)
    (LOut : DataByteListLayout f.fir cert dOut cNil cCons idxNil idxCons eNil eCons)
    (hwf : WorldHasFn s.world (qualified (funName g)) [argNm]
      (.letValue (.bind "_b3_fs")
        (.call "Blake3::address_to_fields" (some [])
          [.call "Blake3::digest_bytes" (some [])
            [.call "Blake3::hash" (some []) [sIn.unwrapExpr argNm]]])
        (qualifyExprF F (WitnessIO.fields32ToDataByteListExpr LOut.toWitnessDesc "_b3_fs"))))
    (hParam : ∀ fd, f.fir.fun? g = some fd → funParamReps f.fir cert g fd = [rIn])
    (hRet : funRetRep f.fir cert g = .data dOut)
    (htrans : ∀ v0 (bytes : List UInt8), sIn.firBytes v0 bytes →
      ∃ (srcArgs : List IxCC.Src.Value) (kSrc : Nat) (vSrc : IxCC.Src.Value),
        IxCC.Recheck.StructuredArgs f srcArgs [v0] ∧
        f.CoveredFO cfg c idx 1 ∧
        (∀ gd, f.anf.global? g = some gd → 1 = gd.ps.length) ∧
        IxCC.Src.run f.src kSrc root srcArgs = .ok vSrc ∧
        (∀ w, (∃ vAnf, IxCC.Fir.Proof.VR f.anf vAnf w) →
          f.srcObs vSrc = IxCC.Fir.obsV w →
          w = firByteList cNil cCons (Blake3.Pure.digest bytes).toList))
    (hTermAtDepth : ∀ v0 (bytes : List UInt8), sIn.firBytes v0 bytes →
      ∃ w, IxCC.Fir.run f.fir
        (IxCCAiur.IxVM.Blake3Linear.blake3LinearByteListFirDepth (IxCCAiur.IxVM.Wire.byteListOfUInt8List bytes))
        g [v0] = .ok w) :
    CertifiedBindingEntry f.fir cert plan s slope slack maxDepth .blake3Hash :=
  CertifiedBindingEntry.ofBlake3HashFromBlake3Linear hSlack hMax fc hchk hslots sIn LOut hwf hParam hRet
    fun v0 bytes hfb => by
      rw [IxCCAiur.IxVM.Blake3Linear.blake3LinearByteList_eq_digest,
          byteListToUInt8List_ofUInt8List_local]
      exact frontFir_run_eq_of_term hf hsrc hexp [v0]
        (firByteList cNil cCons (Blake3.Pure.digest bytes).toList)
        (IxCCAiur.IxVM.Blake3Linear.blake3LinearByteListFirDepth (IxCCAiur.IxVM.Wire.byteListOfUInt8List bytes))
        (htrans v0 bytes hfb) (hTermAtDepth v0 bytes hfb)

/-- **Concrete `FrontFir`-Clocked `Blake3Linear` → `CertifiedBindingEntry` for `blake3.hash_words`:**
combines `BoundLink.body_spec_of_front_fir_clocked` with
`Blake3Linear.blake3LinearByteListWords_firDepth_below_natLimit` (`k ≤ (0 + 1) * (d' + 1) + 136`)
via `CertifiedBindingEntry.ofBlake3HashWordsFromBlake3Linear`. -/
def concreteEntry_blake3HashWords_of_frontFirLinear
    {cfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {f : IxCC.Recheck.FrontFir} (hf : IxCC.Recheck.runFir cfg Psrc c = .ok f)
    {idx : Nat} {addr : IxCC.Ixon.Address} {root : IxCC.Src.CId} {g : FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root))
    (hexp : f.fir.exports[idx]? = some g)
    {cert : ShapeCert} {plan : BigNatPlan} {s : Generic.Source F} {argNm : String}
    {slope slack maxDepth : Nat} {rIn : Rep} {dOut idxC b : Nat} {cOut : CtorInfo}
    {entry : IxCC.Lam.CtorInfo}
    (hSlack : 136 ≤ slack) (hMax : maxDepth ≤ natLimit)
    (fc : TypedGadgets.FieldCompatible64 F) (hchk : checkBlake3World s = true)
    (hslots : BigSlotBridge (F := F) f.fir cert plan g)
    (sIn : StreamInBridge f.fir cert s.world rIn)
    (hlay : BoundLink.DigestWordsLayout f.fir cert dOut cOut idxC entry b)
    (hUnboxed : dataIsPtr f.fir cert (scanFeatures f.fir) dOut = false)
    (hwf : WorldHasFn s.world (qualified (funName g)) [argNm]
      (.letValue (.bind "_b3_ws")
        (.call "Blake3::pack_digest" (some [])
          [.call "Blake3::hash" (some []) [sIn.unwrapExpr argNm]])
        (qualifyExprF F (WitnessIO.fields8ToDigestWordsExpr
          { enumName := dataName dOut, mkCtor := Lower.ctorNameOf idxC cOut.key } "_b3_ws"))))
    (hParam : ∀ fd, f.fir.fun? g = some fd → funParamReps f.fir cert g fd = [rIn])
    (hRet : funRetRep f.fir cert g = .data dOut)
    (htrans : ∀ v0 (bytes : List UInt8), sIn.firBytes v0 bytes →
      ∃ (srcArgs : List IxCC.Src.Value) (kSrc : Nat) (vSrc : IxCC.Src.Value),
        IxCC.Recheck.StructuredArgs f srcArgs [v0] ∧
        f.CoveredFO cfg c idx 1 ∧
        (∀ gd, f.anf.global? g = some gd → 1 = gd.ps.length) ∧
        IxCC.Src.run f.src kSrc root srcArgs = .ok vSrc ∧
        (∀ w, (∃ vAnf, IxCC.Fir.Proof.VR f.anf vAnf w) →
          f.srcObs vSrc = IxCC.Fir.obsV w →
          w = BoundLink.firDigestWords cOut
            (IxCCAiur.IxVM.Blake3Linear.cvOfDigestWords
              (IxCCAiur.IxVM.Blake3Linear.blake3LinearByteListWords
                (IxCCAiur.IxVM.Wire.byteListOfUInt8List bytes)))))
    (hTermAtDepth : ∀ v0 (bytes : List UInt8), sIn.firBytes v0 bytes →
      ∃ w, IxCC.Fir.run f.fir
        (IxCCAiur.IxVM.Blake3Linear.blake3LinearByteListWordsFirDepth
          (IxCCAiur.IxVM.Wire.byteListOfUInt8List bytes))
        g [v0] = .ok w) :
    CertifiedBindingEntry f.fir cert plan s slope slack maxDepth .blake3HashWords :=
  CertifiedBindingEntry.ofBlake3HashWordsFromBlake3Linear hSlack hMax fc hchk hslots sIn hlay hUnboxed
    hwf hParam hRet fun v0 bytes hfb => by
      let kB := IxCCAiur.IxVM.Blake3Linear.blake3LinearByteListWordsFirDepth
        (IxCCAiur.IxVM.Wire.byteListOfUInt8List bytes)
      let vOut := BoundLink.firDigestWords cOut
        (IxCCAiur.IxVM.Blake3Linear.cvOfDigestWords
          (IxCCAiur.IxVM.Blake3Linear.blake3LinearByteListWords
            (IxCCAiur.IxVM.Wire.byteListOfUInt8List bytes)))
      obtain ⟨kUnb, hRunUnb⟩ := BoundLink.body_spec_of_front_fir_obs hf hsrc hexp
        (firSpec := fun vs v => vs = [v0] ∧ v = vOut)
        (fun _ _ ⟨hvs, hv⟩ => by subst hvs; subst hv; exact htrans v0 bytes hfb)
        [v0] vOut ⟨rfl, rfl⟩
      obtain ⟨wB, hRunB⟩ := hTermAtDepth v0 bytes hfb
      have hmono := IxCC.Fir.run_mono f.fir g [v0]
      have h1 : IxCC.Fir.run f.fir (Nat.max kB kUnb) g [v0] = .ok wB :=
        (hmono (Nat.le_max_left kB kUnb) (by dsimp only; rw [hRunB]; intro h; cases h)).trans hRunB
      have h2 : IxCC.Fir.run f.fir (Nat.max kB kUnb) g [v0] = .ok vOut :=
        (hmono (Nat.le_max_right kB kUnb) (by dsimp only; rw [hRunUnb]; intro h; cases h)).trans hRunUnb
      rw [h1] at h2; cases h2
      exact hRunB

/-- **Concrete `FrontFir`-Clocked `Blake3Linear` → `CertifiedBindingEntry` for `blake3.hash_leaf33`:**
discharges `k ≤ 137 ≤ slack` from `Blake3Linear.blake3LinearByteListWords_firDepth_below_natLimit 0`. -/
def concreteEntry_blake3HashLeaf33_of_frontFirLinear
    {cfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {f : IxCC.Recheck.FrontFir} (hf : IxCC.Recheck.runFir cfg Psrc c = .ok f)
    {idx : Nat} {addr : IxCC.Ixon.Address} {root : IxCC.Src.CId} {g : FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root))
    (hexp : f.fir.exports[idx]? = some g)
    {cert : ShapeCert} {plan : BigNatPlan} {s : Generic.Source F} {dNm : String}
    {slope slack maxDepth : Nat} {dIn idxIn bIn dOut idxOut bOut : Nat}
    {cIn cOut : CtorInfo} {eIn eOut : IxCC.Lam.CtorInfo}
    (hSlack : 137 ≤ slack)
    (fc : Gadgets.FieldCompatible F) (hchk : checkBytesPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) f.fir cert plan g)
    (hIn : DigestWordsInLayout f.fir cert dIn cIn idxIn eIn bIn)
    (hOut : BoundLink.DigestWordsLayout f.fir cert dOut cOut idxOut eOut bOut)
    (hwf : WorldHasFn s.world (qualified (funName g)) [dNm]
      (unpackDigestWordsBody dIn (Lower.ctorNameOf idxIn cIn.key)
        (dataIsPtr f.fir cert (scanFeatures f.fir) dIn) "d" (.var dNm) fun ed =>
       packDigestWordsBody dOut (Lower.ctorNameOf idxOut cOut.key)
        (dataIsPtr f.fir cert (scanFeatures f.fir) dOut)
        (.call "BytesPrim::blake3_hash_leaf33" (some []) [ed])))
    (hParam : ∀ fd, f.fir.fun? g = some fd → funParamReps f.fir cert g fd = [.data dIn])
    (hRet : funRetRep f.fir cert g = .data dOut)
    (htrans : ∀ (c' : CtorInfo) (ws : Vector UInt32 8), c'.key = cIn.key →
      ∃ (srcArgs : List IxCC.Src.Value) (kSrc : Nat) (vSrc : IxCC.Src.Value),
        IxCC.Recheck.StructuredArgs f srcArgs [firDigestWordsNat c' (ws.toList.map UInt32.toNat)] ∧
        f.CoveredFO cfg c idx 1 ∧
        (∀ gd, f.anf.global? g = some gd → 1 = gd.ps.length) ∧
        IxCC.Src.run f.src kSrc root srcArgs = .ok vSrc ∧
        (∀ w, (∃ vAnf, IxCC.Fir.Proof.VR f.anf vAnf w) →
          f.srcObs vSrc = IxCC.Fir.obsV w →
          w = BoundLink.firDigestWords cOut
            (Aiur.Library.Blake3.hashModel ((0 : UInt8) :: (Blake3.Pure.cvBytes ws).toList))))
    (hTermAtDepth : ∀ (c' : CtorInfo) (ws : Vector UInt32 8), c'.key = cIn.key →
      let bs := IxCCAiur.IxVM.Wire.byteListOfUInt8List ((0 : UInt8) :: (Blake3.Pure.cvBytes ws).toList)
      ∃ w, IxCC.Fir.run f.fir
        (IxCCAiur.IxVM.Blake3Linear.blake3LinearByteListWordsFirDepth bs)
        g [firDigestWordsNat c' (ws.toList.map UInt32.toNat)] = .ok w) :
    CertifiedBindingEntry f.fir cert plan s slope slack maxDepth .blake3HashLeaf33 :=
  CertifiedBindingEntry.ofBlake3HashLeaf33 fc hchk hslots hIn hOut hwf hParam hRet
    fun c' ws hk =>
      BoundLink.body_spec_of_front_fir_clocked hf hsrc hexp
        (budget := fun _ => slack)
        (firSpec := fun _ vs v =>
          ∃ (c'' : CtorInfo) (ws' : Vector UInt32 8),
            c''.key = cIn.key ∧
            vs = [firDigestWordsNat c'' (ws'.toList.map UInt32.toNat)] ∧
            v = BoundLink.firDigestWords cOut
              (Aiur.Library.Blake3.hashModel ((0 : UInt8) :: (Blake3.Pure.cvBytes ws').toList)))
        (fun _ _ _ ⟨c'', ws', hk', hvs, hv⟩ => by
          subst hvs; subst hv; exact htrans c'' ws' hk')
        (fun _ _ _ ⟨c'', ws', hk', hvs, _⟩ => by
          subst hvs
          obtain ⟨w, hrun⟩ := hTermAtDepth c'' ws' hk'
          let u8s : List UInt8 := (0 : UInt8) :: (Blake3.Pure.cvBytes ws').toList
          let bs : IxCCAiur.IxVM.Wire.ByteList := IxCCAiur.IxVM.Wire.byteListOfUInt8List u8s
          refine ⟨IxCCAiur.IxVM.Blake3Linear.blake3LinearByteListWordsFirDepth bs, w, ?_, hrun⟩
          have hB := IxCCAiur.IxVM.Blake3Linear.blake3LinearByteListWords_firDepth_below_natLimit 0 bs
            (by dsimp only [bs, u8s]; rw [byteListLen_ofUInt8List_local]; simp)
            (by decide)
          omega)
        0 [firDigestWordsNat c' (ws.toList.map UInt32.toNat)]
        (BoundLink.firDigestWords cOut
          (Aiur.Library.Blake3.hashModel ((0 : UInt8) :: (Blake3.Pure.cvBytes ws).toList)))
        ⟨c', ws, hk, rfl, rfl⟩

/-- **Concrete `FrontFir`-Clocked `Blake3Linear` → `CertifiedBindingEntry` for `blake3.hash_node65`:**
discharges `k ≤ 138 ≤ slack` from `Blake3Linear.blake3LinearByteListWords_firDepth_below_natLimit 1`. -/
def concreteEntry_blake3HashNode65_of_frontFirLinear
    {cfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {f : IxCC.Recheck.FrontFir} (hf : IxCC.Recheck.runFir cfg Psrc c = .ok f)
    {idx : Nat} {addr : IxCC.Ixon.Address} {root : IxCC.Src.CId} {g : FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root))
    (hexp : f.fir.exports[idx]? = some g)
    {cert : ShapeCert} {plan : BigNatPlan} {s : Generic.Source F} {lNm rNm : String}
    {slope slack maxDepth : Nat} {dL idxL bL dR idxR bR dOut idxOut bOut : Nat}
    {cL cR cOut : CtorInfo} {eL eR eOut : IxCC.Lam.CtorInfo}
    (hSlack : 138 ≤ slack)
    (fc : Gadgets.FieldCompatible F) (hchk : checkBytesPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) f.fir cert plan g)
    (hL : DigestWordsInLayout f.fir cert dL cL idxL eL bL)
    (hR : DigestWordsInLayout f.fir cert dR cR idxR eR bR)
    (hOut : BoundLink.DigestWordsLayout f.fir cert dOut cOut idxOut eOut bOut)
    (hlr : lNm ≠ rNm)
    (hrFresh : rNm ∉ (List.range 8).map fun i => s!"_bp_{"l"}_{i}")
    (hwf : WorldHasFn s.world (qualified (funName g)) [lNm, rNm]
      (unpackDigestWordsBody dL (Lower.ctorNameOf idxL cL.key)
        (dataIsPtr f.fir cert (scanFeatures f.fir) dL) "l" (.var lNm) fun el =>
       unpackDigestWordsBody dR (Lower.ctorNameOf idxR cR.key)
        (dataIsPtr f.fir cert (scanFeatures f.fir) dR) "r" (.var rNm) fun er =>
       packDigestWordsBody dOut (Lower.ctorNameOf idxOut cOut.key)
        (dataIsPtr f.fir cert (scanFeatures f.fir) dOut)
        (.call "BytesPrim::blake3_hash_node65" (some []) [el, er])))
    (hParam : ∀ fd, f.fir.fun? g = some fd → funParamReps f.fir cert g fd = [.data dL, .data dR])
    (hRet : funRetRep f.fir cert g = .data dOut)
    (htrans : ∀ (cL' cR' : CtorInfo) (wsL wsR : Vector UInt32 8),
      cL'.key = cL.key → cR'.key = cR.key →
      ∃ (srcArgs : List IxCC.Src.Value) (kSrc : Nat) (vSrc : IxCC.Src.Value),
        IxCC.Recheck.StructuredArgs f srcArgs
          [firDigestWordsNat cL' (wsL.toList.map UInt32.toNat),
           firDigestWordsNat cR' (wsR.toList.map UInt32.toNat)] ∧
        f.CoveredFO cfg c idx 2 ∧
        (∀ gd, f.anf.global? g = some gd → 2 = gd.ps.length) ∧
        IxCC.Src.run f.src kSrc root srcArgs = .ok vSrc ∧
        (∀ w, (∃ vAnf, IxCC.Fir.Proof.VR f.anf vAnf w) →
          f.srcObs vSrc = IxCC.Fir.obsV w →
          w = BoundLink.firDigestWords cOut
            (Aiur.Library.Blake3.hashModel
              ((1 : UInt8) :: ((Blake3.Pure.cvBytes wsL).toList ++ (Blake3.Pure.cvBytes wsR).toList)))))
    (hTermAtDepth : ∀ (cL' cR' : CtorInfo) (wsL wsR : Vector UInt32 8),
      cL'.key = cL.key → cR'.key = cR.key →
      let bs := IxCCAiur.IxVM.Wire.byteListOfUInt8List
        ((1 : UInt8) :: ((Blake3.Pure.cvBytes wsL).toList ++ (Blake3.Pure.cvBytes wsR).toList))
      ∃ w, IxCC.Fir.run f.fir
        (IxCCAiur.IxVM.Blake3Linear.blake3LinearByteListWordsFirDepth bs)
        g [firDigestWordsNat cL' (wsL.toList.map UInt32.toNat),
           firDigestWordsNat cR' (wsR.toList.map UInt32.toNat)] = .ok w) :
    CertifiedBindingEntry f.fir cert plan s slope slack maxDepth .blake3HashNode65 :=
  CertifiedBindingEntry.ofBlake3HashNode65 fc hchk hslots hL hR hOut hlr hrFresh hwf hParam hRet
    fun cL' cR' wsL wsR hkL hkR =>
      BoundLink.body_spec_of_front_fir_clocked hf hsrc hexp
        (budget := fun _ => slack)
        (firSpec := fun _ vs v =>
          ∃ (cL'' cR'' : CtorInfo) (wsL' wsR' : Vector UInt32 8),
            cL''.key = cL.key ∧ cR''.key = cR.key ∧
            vs = [firDigestWordsNat cL'' (wsL'.toList.map UInt32.toNat),
                  firDigestWordsNat cR'' (wsR'.toList.map UInt32.toNat)] ∧
            v = BoundLink.firDigestWords cOut (Aiur.Library.Blake3.hashModel
              ((1 : UInt8) :: ((Blake3.Pure.cvBytes wsL').toList ++ (Blake3.Pure.cvBytes wsR').toList))))
        (fun _ _ _ ⟨cL'', cR'', wsL', wsR', hkL', hkR', hvs, hv⟩ => by
          subst hvs; subst hv; exact htrans cL'' cR'' wsL' wsR' hkL' hkR')
        (fun _ _ _ ⟨cL'', cR'', wsL', wsR', hkL', hkR', hvs, _⟩ => by
          subst hvs
          obtain ⟨w, hrun⟩ := hTermAtDepth cL'' cR'' wsL' wsR' hkL' hkR'
          let u8s : List UInt8 :=
            (1 : UInt8) :: ((Blake3.Pure.cvBytes wsL').toList ++ (Blake3.Pure.cvBytes wsR').toList)
          let bs : IxCCAiur.IxVM.Wire.ByteList := IxCCAiur.IxVM.Wire.byteListOfUInt8List u8s
          refine ⟨IxCCAiur.IxVM.Blake3Linear.blake3LinearByteListWordsFirDepth bs, w, ?_, hrun⟩
          have hB := IxCCAiur.IxVM.Blake3Linear.blake3LinearByteListWords_firDepth_below_natLimit 1 bs
            (by dsimp only [bs, u8s]; rw [byteListLen_ofUInt8List_local]; simp)
            (by decide)
          omega)
        0 [firDigestWordsNat cL' (wsL.toList.map UInt32.toNat),
           firDigestWordsNat cR' (wsR.toList.map UInt32.toNat)]
        (BoundLink.firDigestWords cOut (Aiur.Library.Blake3.hashModel
          ((1 : UInt8) :: ((Blake3.Pure.cvBytes wsL).toList ++ (Blake3.Pure.cvBytes wsR).toList))))
        ⟨cL', cR', wsL, wsR, hkL, hkR, rfl, rfl⟩

end ConcreteBlake3FrontFirBridges

/-! ## Section 5: Closed Concrete 19-Function `IxCC.Fir.Program` Non-Vacuity Witness

Constructs a concrete, closed `IxCC.Fir.Program` (`concretePrim19Program`) hosting ALL 19 concrete
Fir bodies (`FunId` `0..18`) simultaneously and proves `concretePrim19Program_all19_simulate`:
every single one of the 19 `ixvm.prim.*` + `ixvm.bytes.*` operations executes cleanly under real
`IxCC.Fir.run` at its exact proved clock bound. -/

section ClosedConcreteProgramWitness

def concreteCFalse : CtorInfo :=
  { key := .src 0, tag := 0, nobj := 0, fieldKinds := [] }

def concreteCTrue : CtorInfo :=
  { key := .src 1, tag := 1, nobj := 0, fieldKinds := [] }

def concreteCSignedNat : CtorInfo :=
  { key := .src 2, tag := 0, nobj := 2, fieldKinds := [.shared, .shared] }

def concreteCNil : CtorInfo :=
  { key := .src 3, tag := 0, nobj := 0, fieldKinds := [] }

def concreteCCons : CtorInfo :=
  { key := .src 4, tag := 1, nobj := 2, fieldKinds := [.shared, .shared] }

def concreteCQuad4 : CtorInfo :=
  { key := .src 5, tag := 0, nobj := 4, fieldKinds := List.replicate 4 .shared }

def concreteCDigestWords : CtorInfo :=
  { key := .src 6, tag := 0, nobj := 8, fieldKinds := List.replicate 8 .shared }

private def concreteLamCtors : List IxCC.Lam.CtorInfo :=
  [ { key := .src 0, tag := 0, arity := 0 }
  , { key := .src 1, tag := 1, arity := 0 }
  , { key := .src 2, tag := 0, arity := 2 }
  , { key := .src 3, tag := 0, arity := 0 }
  , { key := .src 4, tag := 1, arity := 2 }
  , { key := .src 5, tag := 0, arity := 4 }
  , { key := .src 6, tag := 0, arity := 8 } ]

private def concreteKnown : IxCC.Lam.Known :=
  { boolFalse := some (.src 0)
  , boolTrue := some (.src 1)
  , listNil := some (.src 3)
  , listCons := some (.src 4) }

private def mkConcreteFun (fid : FunId) (params : List (IxCC.Fir.Var × IxCC.Fir.Rep)) (body : Code) : Fun :=
  { key := .const fid default, params, body }

/-- Closed concrete `IxCC.Fir.Program` containing all 19 `ixvm.prim.*` + `ixvm.bytes.*` Fir functions:
- `0`: `ixvm.prim.bitvec_to_nat`
- `1`: `ixvm.prim.bitvec_ult`
- `2`: `ixvm.bytes.byte_crumbs4`
- `3`: `ixvm.bytes.digest_words_eq`
- `4`: `ixvm.prim.int_nat_abs`
- `5`: `ixvm.prim.int_neg`
- `6`: `ixvm.prim.int_mul`
- `7`: `ixvm.prim.int_pow`
- `8`: `ixvm.prim.int_add`
- `9`: `ixvm.prim.int_sub`
- `10`: `ixvm.prim.int_ediv`
- `11`: `ixvm.prim.int_emod`
- `12`: `ixvm.prim.int_bmod`
- `13`: `ixvm.prim.int_bdiv`
- `14`: `ixvm.prim.str_utf8_encode`
- `15`: `ixvm.prim.str_byte_size`
- `16`: `ixvm.prim.str_append`
- `17`: `ixvm.prim.str_eq`
- `18`: `ixvm.prim.str_last_char` -/
def concretePrim19Program : Program :=
  let m : IxCC.Src.NatMap Fun :=
    ((((((((((((((((((IxCC.Src.NatMap.leaf
      |>.insert 0 (mkConcreteFun 0 [(0, .word), (1, .word)] firCodeBitVecToNat))
      |>.insert 1 (mkConcreteFun 1 [(0, .word), (1, .word), (2, .word)]
            (firCodeBitVecUlt concreteCFalse concreteCTrue false)))
      |>.insert 2 (mkConcreteFun 2 [(0, .word)] (firCodeByteCrumbs4 concreteCQuad4)))
      |>.insert 3 (mkConcreteFun 3 [(0, .obj), (1, .obj)]
            (firCodeDigestWordsEq concreteCDigestWords.key concreteCFalse concreteCTrue false)))
      |>.insert 4 (mkConcreteFun 4 [(0, .obj)] (firCodeIntNatAbs concreteCSignedNat.key)))
      |>.insert 5 (mkConcreteFun 5 [(0, .obj)]
            (firCodeIntNeg concreteCSignedNat concreteCFalse concreteCTrue)))
      |>.insert 6 (mkConcreteFun 6 [(0, .obj), (1, .obj)]
            (firCodeIntMul concreteCSignedNat concreteCFalse concreteCTrue)))
      |>.insert 7 (mkConcreteFun 7 [(0, .obj), (1, .word)]
            (firCodeIntPow concreteCSignedNat concreteCFalse concreteCTrue)))
      |>.insert 8 (mkConcreteFun 8 [(0, .obj), (1, .obj)]
            (firCodeIntAdd concreteCSignedNat concreteCFalse concreteCTrue)))
      |>.insert 9 (mkConcreteFun 9 [(0, .obj), (1, .obj)]
            (firCodeIntSub concreteCSignedNat concreteCFalse concreteCTrue)))
      |>.insert 10 (mkConcreteFun 10 [(0, .obj), (1, .obj)]
            (firCodeIntEdiv concreteCSignedNat concreteCFalse concreteCTrue)))
      |>.insert 11 (mkConcreteFun 11 [(0, .obj), (1, .obj)]
            (firCodeIntEmod concreteCSignedNat concreteCFalse concreteCTrue)))
      |>.insert 12 (mkConcreteFun 12 [(0, .obj), (1, .word)]
            (firCodeIntBmod concreteCSignedNat concreteCFalse concreteCTrue)))
      |>.insert 13 (mkConcreteFun 13 [(0, .obj), (1, .word)]
            (firCodeIntBdiv concreteCSignedNat concreteCFalse concreteCTrue)))
      |>.insert 14 (mkConcreteFun 14 [(0, .word), (1, .obj)]
            (firCodeStrUtf8Encode concreteCCons concreteCFalse concreteCTrue)))
      |>.insert 15 (mkConcreteFun 15 [(0, .obj)]
            (firCodeStrByteSize 15 concreteCNil concreteCCons)))
      |>.insert 16 (mkConcreteFun 16 [(0, .obj), (1, .obj)]
            (firCodeStrAppend 16 concreteCNil concreteCCons)))
      |>.insert 17 (mkConcreteFun 17 [(0, .obj), (1, .obj)]
            (firCodeStrEq 17 concreteCNil concreteCCons concreteCFalse concreteCTrue)))
      |>.insert 18 (mkConcreteFun 18 [(0, .obj)]
            (firCodeStrLastChar concreteCNil concreteCCons concreteCFalse concreteCTrue))
  { funs := m
  , size := 19
  , exports := List.range 19
  , ctors := concreteLamCtors
  , known := concreteKnown }

theorem concretePrim19Program_boolPins :
    FirBoolPins concretePrim19Program concreteCFalse concreteCTrue where
  falseKey := rfl
  trueKey := rfl
  falseInfo := by rfl
  trueInfo := by rfl
  falseArity := rfl
  trueArity := rfl
  keyNe := by decide

private theorem firSignedNatVal_concrete (a : Ix.Kernel.SignedNat) :
    FirSignedNatVal concreteCSignedNat.key concreteCFalse.key concreteCTrue.key
      (firSignedNat concreteCSignedNat concreteCFalse concreteCTrue a) a := by
  cases a with | mk neg mag =>
  refine ⟨concreteCSignedNat, if neg then concreteCTrue else concreteCFalse, rfl, ?_, ?_⟩
  · cases neg <;> rfl
  · cases neg <;> rfl

/-- **Closed Concrete 19-Binding Non-Vacuity Theorem:**
in `concretePrim19Program`, EVERY SINGLE ONE of the 19 concrete `ixvm.prim.*` + `ixvm.bytes.*`
Fir functions executes under real `IxCC.Fir.run` at its exact proved clock bound and returns the
exact kernel specification value. -/
theorem concretePrim19Program_all19_simulate :
    (∀ w n, IxCC.Fir.run concretePrim19Program 1 0 [.lit (.nat w), .lit (.nat n)] =
      .ok (.lit (.nat (Ix.Kernel.primBitVecToNat w n)))) ∧
    (∀ w l r_, IxCC.Fir.run concretePrim19Program 1 1 [.lit (.nat w), .lit (.nat l), .lit (.nat r_)] =
      .ok (firBoolVal concreteCFalse concreteCTrue (Ix.Kernel.primBitVecUlt w l r_))) ∧
    (∀ n, IxCC.Fir.run concretePrim19Program 1 2 [.lit (.nat n)] =
      .ok (firQuad4 concreteCQuad4 (n % 4) ((n / 4) % 4) ((n / 16) % 4) ((n / 64) % 4))) ∧
    (∀ nsA nsB, nsA.length = 8 → nsB.length = 8 →
      IxCC.Fir.run concretePrim19Program 1 3
        [firDigestWordsNat concreteCDigestWords nsA,
         firDigestWordsNat concreteCDigestWords nsB] =
      .ok (firBoolVal concreteCFalse concreteCTrue (decide (nsA = nsB)))) ∧
    (∀ a, IxCC.Fir.run concretePrim19Program 1 4
        [firSignedNat concreteCSignedNat concreteCFalse concreteCTrue a] =
      .ok (.lit (.nat (Ix.Kernel.primIntNatAbs a)))) ∧
    (∀ a, IxCC.Fir.run concretePrim19Program 1 5
        [firSignedNat concreteCSignedNat concreteCFalse concreteCTrue a] =
      .ok (firSignedNat concreteCSignedNat concreteCFalse concreteCTrue (Ix.Kernel.primIntNeg a))) ∧
    (∀ a b, IxCC.Fir.run concretePrim19Program 1 6
        [firSignedNat concreteCSignedNat concreteCFalse concreteCTrue a,
         firSignedNat concreteCSignedNat concreteCFalse concreteCTrue b] =
      .ok (firSignedNat concreteCSignedNat concreteCFalse concreteCTrue (Ix.Kernel.primIntMul a b))) ∧
    (∀ a e, IxCC.Fir.run concretePrim19Program 1 7
        [firSignedNat concreteCSignedNat concreteCFalse concreteCTrue a, .lit (.nat e)] =
      .ok (firSignedNat concreteCSignedNat concreteCFalse concreteCTrue (Ix.Kernel.primIntPow a e))) ∧
    (∀ a b, IxCC.Fir.run concretePrim19Program 1 8
        [firSignedNat concreteCSignedNat concreteCFalse concreteCTrue a,
         firSignedNat concreteCSignedNat concreteCFalse concreteCTrue b] =
      .ok (firSignedNat concreteCSignedNat concreteCFalse concreteCTrue (Ix.Kernel.primIntAdd a b))) ∧
    (∀ a b, IxCC.Fir.run concretePrim19Program 1 9
        [firSignedNat concreteCSignedNat concreteCFalse concreteCTrue a,
         firSignedNat concreteCSignedNat concreteCFalse concreteCTrue b] =
      .ok (firSignedNat concreteCSignedNat concreteCFalse concreteCTrue (Ix.Kernel.primIntSub a b))) ∧
    (∀ a b, IxCC.Fir.run concretePrim19Program 1 10
        [firSignedNat concreteCSignedNat concreteCFalse concreteCTrue a,
         firSignedNat concreteCSignedNat concreteCFalse concreteCTrue b] =
      .ok (firSignedNat concreteCSignedNat concreteCFalse concreteCTrue (Ix.Kernel.primIntEdiv a b))) ∧
    (∀ a b, IxCC.Fir.run concretePrim19Program 1 11
        [firSignedNat concreteCSignedNat concreteCFalse concreteCTrue a,
         firSignedNat concreteCSignedNat concreteCFalse concreteCTrue b] =
      .ok (firSignedNat concreteCSignedNat concreteCFalse concreteCTrue (Ix.Kernel.primIntEmod a b))) ∧
    (∀ a m, IxCC.Fir.run concretePrim19Program 1 12
        [firSignedNat concreteCSignedNat concreteCFalse concreteCTrue a, .lit (.nat m)] =
      .ok (firSignedNat concreteCSignedNat concreteCFalse concreteCTrue (Ix.Kernel.primIntBmod a m))) ∧
    (∀ a m, IxCC.Fir.run concretePrim19Program 1 13
        [firSignedNat concreteCSignedNat concreteCFalse concreteCTrue a, .lit (.nat m)] =
      .ok (firSignedNat concreteCSignedNat concreteCFalse concreteCTrue (Ix.Kernel.primIntBdiv a m))) ∧
    (∀ (ch : Char) bs, IxCC.Fir.run concretePrim19Program 1 14
        [.lit (.nat ch.toNat), firByteList concreteCNil concreteCCons bs] =
      .ok (firByteList concreteCNil concreteCCons (Ix.Kernel.primUtf8EncodePrepend ch.toNat bs))) ∧
    (∀ sa, IxCC.Fir.run concretePrim19Program (sa.length + 1) 15
        [firByteList concreteCNil concreteCCons sa] =
      .ok (.lit (.nat (Ix.Kernel.primBytesLen sa)))) ∧
    (∀ sa sb, IxCC.Fir.run concretePrim19Program (sa.length + 1) 16
        [firByteList concreteCNil concreteCCons sa, firByteList concreteCNil concreteCCons sb] =
      .ok (firByteList concreteCNil concreteCCons (Ix.Kernel.primBytesAppend sa sb))) ∧
    (∀ sa sb, IxCC.Fir.run concretePrim19Program (KernelPrimSpec.bytesCommonPrefixLen sa sb + 1) 17
        [firByteList concreteCNil concreteCCons sa, firByteList concreteCNil concreteCCons sb] =
      .ok (firBoolVal concreteCFalse concreteCTrue (Ix.Kernel.primBytesEq sa sb))) ∧
    (∀ bs, IxCC.Fir.run concretePrim19Program (utf8DecodeSteps bs + 1) 18
        [firByteList concreteCNil concreteCCons bs] =
      .ok (.lit (.nat (Ix.Kernel.primUtf8LastChar bs)))) := by
  have hp := concretePrim19Program_boolPins
  have hne : concreteCNil.key ≠ concreteCCons.key := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w n; exact firRun_bitVecToNat (P := concretePrim19Program) (g := 0) (r0 := .word) (r1 := .word)
      (by rfl) rfl rfl w n
  · intro w l r_; simpa using firRun_bitVecUlt_raw (P := concretePrim19Program) (g := 1)
      (cFalse := concreteCFalse) (cTrue := concreteCTrue)
      (r0 := .word) (r1 := .word) (r2 := .word) (asFieldNat := false) hp (by rfl) rfl rfl w l r_
  · intro n; exact firRun_byteCrumbs4 (P := concretePrim19Program) (g := 2) (cOut := concreteCQuad4)
      (r0 := .word) rfl (by rfl) rfl rfl n
  · intro nsA nsB hlA hlB; simpa using firRun_digestWordsEq_raw (P := concretePrim19Program) (g := 3)
      (ck := concreteCDigestWords.key) (cA := concreteCDigestWords) (cB := concreteCDigestWords)
      (cFalse := concreteCFalse) (cTrue := concreteCTrue)
      (r0 := .obj) (r1 := .obj) (asFieldNat := false) hp (by rfl) rfl rfl rfl rfl hlA hlB
  · intro a; exact firRun_intNatAbs (P := concretePrim19Program) (g := 4)
      (cMk := concreteCSignedNat) (cFalse := concreteCFalse) (cTrue := concreteCTrue) (r0 := .obj)
      (by rfl) rfl rfl (firSignedNatVal_concrete a)
  · intro a; exact firRun_intNeg (P := concretePrim19Program) (g := 5)
      (cMk := concreteCSignedNat) (cFalse := concreteCFalse) (cTrue := concreteCTrue) (r0 := .obj)
      hp rfl (by rfl) rfl rfl (firSignedNatVal_concrete a)
  · intro a b; exact firRun_intMul (P := concretePrim19Program) (g := 6)
      (cMk := concreteCSignedNat) (cFalse := concreteCFalse) (cTrue := concreteCTrue) (r0 := .obj) (r1 := .obj)
      hp rfl (by rfl) rfl rfl (firSignedNatVal_concrete a) (firSignedNatVal_concrete b)
  · intro a e; exact firRun_intPow (P := concretePrim19Program) (g := 7)
      (cMk := concreteCSignedNat) (cFalse := concreteCFalse) (cTrue := concreteCTrue) (r0 := .obj) (r1 := .word)
      hp rfl (by rfl) rfl rfl e (firSignedNatVal_concrete a)
  · intro a b; exact firRun_intAdd (P := concretePrim19Program) (g := 8)
      (cMk := concreteCSignedNat) (cFalse := concreteCFalse) (cTrue := concreteCTrue) (r0 := .obj) (r1 := .obj)
      hp rfl (by rfl) rfl rfl (firSignedNatVal_concrete a) (firSignedNatVal_concrete b)
  · intro a b; exact firRun_intSub (P := concretePrim19Program) (g := 9)
      (cMk := concreteCSignedNat) (cFalse := concreteCFalse) (cTrue := concreteCTrue) (r0 := .obj) (r1 := .obj)
      hp rfl (by rfl) rfl rfl (firSignedNatVal_concrete a) (firSignedNatVal_concrete b)
  · intro a b; exact firRun_intEdiv (P := concretePrim19Program) (g := 10)
      (cMk := concreteCSignedNat) (cFalse := concreteCFalse) (cTrue := concreteCTrue) (r0 := .obj) (r1 := .obj)
      hp rfl (by rfl) rfl rfl (firSignedNatVal_concrete a) (firSignedNatVal_concrete b)
  · intro a b; exact firRun_intEmod (P := concretePrim19Program) (g := 11)
      (cMk := concreteCSignedNat) (cFalse := concreteCFalse) (cTrue := concreteCTrue) (r0 := .obj) (r1 := .obj)
      hp rfl (by rfl) rfl rfl (firSignedNatVal_concrete a) (firSignedNatVal_concrete b)
  · intro a m; exact firRun_intBmod (P := concretePrim19Program) (g := 12)
      (cMk := concreteCSignedNat) (cFalse := concreteCFalse) (cTrue := concreteCTrue) (r0 := .obj) (r1 := .word)
      hp rfl (by rfl) rfl rfl m (firSignedNatVal_concrete a)
  · intro a m; exact firRun_intBdiv (P := concretePrim19Program) (g := 13)
      (cMk := concreteCSignedNat) (cFalse := concreteCFalse) (cTrue := concreteCTrue) (r0 := .obj) (r1 := .word)
      hp rfl (by rfl) rfl rfl m (firSignedNatVal_concrete a)
  · intro ch bs; exact firRun_strUtf8Encode (P := concretePrim19Program) (g := 14)
      (cNil := concreteCNil) (cCons := concreteCCons) (cFalse := concreteCFalse) (cTrue := concreteCTrue)
      (r0 := .word) (r1 := .obj) hp rfl (by rfl) rfl rfl ch bs
  · intro sa; exact firRun_strByteSize (P := concretePrim19Program) (g := 15)
      (cNil := concreteCNil) (cCons := concreteCCons) (r0 := .obj) hne (by rfl) rfl rfl sa
  · intro sa sb; exact firRun_strAppend (P := concretePrim19Program) (g := 16)
      (cNil := concreteCNil) (cCons := concreteCCons) (r0 := .obj) (r1 := .obj) hne rfl (by rfl) rfl rfl sa sb
  · intro sa sb; exact firRun_strEq (P := concretePrim19Program) (g := 17)
      (cNil := concreteCNil) (cCons := concreteCCons) (cFalse := concreteCFalse) (cTrue := concreteCTrue)
      (r0 := .obj) (r1 := .obj) hp hne (by rfl) rfl rfl sa sb
  · intro bs; exact firRun_strLastChar (P := concretePrim19Program) (g := 18)
      (cNil := concreteCNil) (cCons := concreteCCons) (cFalse := concreteCFalse) (cTrue := concreteCTrue)
      (r0 := .obj) hp hne (by rfl) rfl rfl bs

end ClosedConcreteProgramWitness

/-! ## Axiom Fences -/

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.concreteEntry_bitVecToNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms concreteEntry_bitVecToNat

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.concreteEntry_bitVecUlt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms concreteEntry_bitVecUlt

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.concreteEntry_byteCrumbs4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms concreteEntry_byteCrumbs4

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.concreteEntry_digestWordsEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms concreteEntry_digestWordsEq

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.concreteEntry_intNatAbs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms concreteEntry_intNatAbs

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.concreteEntry_intNeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms concreteEntry_intNeg

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.concreteEntry_intMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms concreteEntry_intMul

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.concreteEntry_intPow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms concreteEntry_intPow

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.concreteEntry_intAdd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms concreteEntry_intAdd

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.concreteEntry_intSub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms concreteEntry_intSub

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.concreteEntry_intEdiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms concreteEntry_intEdiv

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.concreteEntry_intEmod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms concreteEntry_intEmod

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.concreteEntry_intBmod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms concreteEntry_intBmod

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.concreteEntry_intBdiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms concreteEntry_intBdiv

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.concreteEntry_strUtf8Encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms concreteEntry_strUtf8Encode

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.concreteEntry_strByteSizeBigNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms concreteEntry_strByteSizeBigNat

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.concreteEntry_strByteSizeField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms concreteEntry_strByteSizeField

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.concreteEntry_strAppend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms concreteEntry_strAppend

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.concreteEntry_strEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms concreteEntry_strEq

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.concreteEntry_strLastChar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms concreteEntry_strLastChar

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.concreteEntry_strLastCharBigNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms concreteEntry_strLastCharBigNat

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.concreteEntry_blake3Hash_of_frontFirLinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms concreteEntry_blake3Hash_of_frontFirLinear

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.concreteEntry_blake3HashWords_of_frontFirLinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms concreteEntry_blake3HashWords_of_frontFirLinear

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.concreteEntry_blake3HashLeaf33_of_frontFirLinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms concreteEntry_blake3HashLeaf33_of_frontFirLinear

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.concreteEntry_blake3HashNode65_of_frontFirLinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms concreteEntry_blake3HashNode65_of_frontFirLinear

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.concretePrim19Program_all19_simulate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms concretePrim19Program_all19_simulate

/-! ## Section 6: `ClockedFrontBounds` Zero-`hLamClk`/`hAnfClk` Wiring for All 23 Certified Bindings

Wires `IxCC.Recheck.Proof.ClockedFrontBounds` directly into `CertifiedBindings23Concrete`:
1. **Subsection 6.1 (19-Function Concrete Witness `concretePrimBytesFirProg`):**
   Kernel-checked `checkDepthTable` (`by decide`, 15 O(1) ops), `checkStructRecFun` (`by decide`,
   `str_byte_size`, `str_append`, `str_eq`), exact semantic compression (`str_eq`, `str_last_char`),
   and a unified unconditional `IxCC.Fir.FirCallBudget concretePrimBytesFirProg concretePrim19Budget`
   lifting into `Recheck.runFir` + `Src.run` with ZERO `hLamClk`/`hAnfClk` hypotheses.
2. **Subsection 6.2 (4-Function `Blake3Linear` Concrete Witness `concreteBlake3LinearFirProg`):**
   Kernel-checked `checkDepthTable` (`by decide`, all DAG helpers `mix4..digestWordsToByteList`),
   `checkStructRecFun` (`by decide`, `mergeLoop` and `finalizeStack`), and multi-level
   `IxCC.Fir.FirCallBudget concreteBlake3LinearFirProg concreteBlake3LinearBudget` covering all 4
   BLAKE3 entrypoints (`blake3.hash_words`, `blake3.hash`, `blake3.hash_leaf33`, `blake3.hash_node65`)
   at strictly linear call depth.
3. **Subsection 6.3 (Zero-`hLamClk`/`hAnfClk`/`hTermAtDepth` `CertifiedBindingEntry` & `CertifiedBindings23Cert`):**
   Bridges `checkDepthTable`, `checkStructRecFun`, and `FirCallBudget` through `ClockedFrontBounds`
   into `CertifiedBindingEntry` for all 23 certified bindings and assembles `CertifiedBindings23Cert`
   + `BigBoundHookBelow` directly from `IxCC.Recheck.runFir` + `IxCC.Src.run`. -/

section ClockedFrontBoundsPrim19

/-- Wave 16 canonical alias for the closed 19-function `IxCC.Fir.Program` witness. -/
abbrev concretePrimBytesFirProg : Program := concretePrim19Program

/-- Static call-depth table certifying all 15 O(1) `ixvm.prim.*` + `ixvm.bytes.*` functions
(`FunId` `0..14`) at exact depth `1`. -/
def concretePrim15DepthTable : List (FunId × Nat) :=
  (List.range 15).map fun i => (i, 1)

/-- **Decidable `checkDepthTable` certificate (15/15 O(1) ops):** kernel-verified by `decide`! -/
theorem concretePrim19Program_checkDepthTable_15 :
    IxCC.Fir.checkDepthTable concretePrimBytesFirProg concretePrim15DepthTable = true := by
  decide

theorem concretePrim15DepthTable_lookup (g : FunId) (hg : g < 15) :
    IxCC.Fir.lookupDepth concretePrim15DepthTable g = some 1 := by
  interval_cases g <;> rfl

/-- Any terminating `Fir.run` of any of the 15 O(1) ops (`FunId < 15`) in `concretePrimBytesFirProg`
compresses unconditionally to exact clock `1` via `ClockedFrontBounds.fir_run_of_checkDepthTable`. -/
theorem concretePrim19Program_compress_o1 {g : FunId} (hg : g < 15)
    {kAny : Nat} {args : List Val} {w : Val}
    (h : IxCC.Fir.run concretePrimBytesFirProg kAny g args = .ok w) :
    IxCC.Fir.run concretePrimBytesFirProg 1 g args = .ok w :=
  IxCC.Fir.fir_run_of_checkDepthTable concretePrim19Program_checkDepthTable_15
    (concretePrim15DepthTable_lookup g hg) h

/-- **Decidable `checkStructRecFun` certificate for `ixvm.prim.str_byte_size` (`FunId 15`):**
structurally recursive on param `0`, constructor `concreteCCons`, field `1`, helper depth `0`. -/
theorem concretePrim19Program_checkStructRec_strByteSize :
    IxCC.Fir.checkStructRecFun concretePrimBytesFirProg concretePrim15DepthTable
      15 0 concreteCCons.key 1 0 = true := by
  decide

/-- **Decidable `checkStructRecFun` certificate for `ixvm.prim.str_append` (`FunId 16`):**
structurally recursive on param `0`, constructor `concreteCCons`, field `1`, helper depth `0`. -/
theorem concretePrim19Program_checkStructRec_strAppend :
    IxCC.Fir.checkStructRecFun concretePrimBytesFirProg concretePrim15DepthTable
      16 0 concreteCCons.key 1 0 = true := by
  decide

/-- **Decidable `checkStructRecFun` certificate for `ixvm.prim.str_eq` (`FunId 17`, param `0`).** -/
theorem concretePrim19Program_checkStructRec_strEq_arg0 :
    IxCC.Fir.checkStructRecFun concretePrimBytesFirProg concretePrim15DepthTable
      17 0 concreteCCons.key 1 0 = true := by
  decide

/-- **Decidable `checkStructRecFun` certificate for `ixvm.prim.str_eq` (`FunId 17`, param `1`).** -/
theorem concretePrim19Program_checkStructRec_strEq_arg1 :
    IxCC.Fir.checkStructRecFun concretePrimBytesFirProg concretePrim15DepthTable
      17 1 concreteCCons.key 1 0 = true := by
  decide

/-- Exact correspondence between `ClockedFrontBounds`'s `IxCC.Fir.valMeasure` and `firByteList` length. -/
theorem valMeasure_firByteList (K : IxCC.Lam.Known) {cNil cCons : CtorInfo}
    (hne : cNil.key ≠ cCons.key) :
    ∀ bs : List UInt8,
      IxCC.Fir.valMeasure K cCons.key 1 (firByteList cNil cCons bs) = bs.length
  | [] => by
    rw [firByteList, IxCC.Fir.valMeasure]
    simp [hne]
  | _ :: rest => by
    rw [firByteList, IxCC.Fir.valMeasure]
    simp only [↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero, List.length_cons]
    rw [valMeasure_firByteList K hne rest]
    omega

/-- Exact correspondence between `IxCC.Fir.valMeasure` and `FirByteListVal` length. -/
theorem valMeasure_of_firByteListVal (K : IxCC.Lam.Known) {kNil kCons : IxCC.Key.CtorKey}
    (hne : kNil ≠ kCons) :
    ∀ {bs : List UInt8} {v : Val}, FirByteListVal kNil kCons bs v →
      IxCC.Fir.valMeasure K kCons 1 v = bs.length
  | _, _, .nil hk => by
    rw [IxCC.Fir.valMeasure]
    simp [hk, hne]
  | _, _, .cons hk htl => by
    rw [IxCC.Fir.valMeasure]
    simp only [hk, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero, List.length_cons]
    rw [valMeasure_of_firByteListVal K hne htl]
    omega

theorem concretePrim19Program_compress_strByteSize {kAny : Nat} {args : List Val} {w : Val}
    (h : IxCC.Fir.run concretePrimBytesFirProg kAny 15 args = .ok w) :
    IxCC.Fir.run concretePrimBytesFirProg
      (IxCC.Fir.valMeasure concretePrimBytesFirProg.known concreteCCons.key 1 (args.getD 0 .erased) + 1)
      15 args = .ok w := by
  simpa using IxCC.Fir.fir_run_of_checkStructRecFun
    concretePrim19Program_checkDepthTable_15 concretePrim19Program_checkStructRec_strByteSize h

theorem concretePrim19Program_compress_strAppend {kAny : Nat} {args : List Val} {w : Val}
    (h : IxCC.Fir.run concretePrimBytesFirProg kAny 16 args = .ok w) :
    IxCC.Fir.run concretePrimBytesFirProg
      (IxCC.Fir.valMeasure concretePrimBytesFirProg.known concreteCCons.key 1 (args.getD 0 .erased) + 1)
      16 args = .ok w := by
  simpa using IxCC.Fir.fir_run_of_checkStructRecFun
    concretePrim19Program_checkDepthTable_15 concretePrim19Program_checkStructRec_strAppend h

/-- Exact common-prefix spine measure on pairs of `Fir.Val` values (matches `bytesCommonPrefixLen`
on `firByteList`s and bounds `str_eq` tightly even when inputs differ early). -/
def valCommonPrefixMeasure (cKey : IxCC.Key.CtorKey) : Val → Val → Nat
  | .ctor c0 fs0, .ctor c1 fs1 =>
    if c0.key = cKey ∧ c1.key = cKey then
      match fs0[0]?, fs1[0]?, ht0 : fs0[1]?, fs1[1]? with
      | some (Val.lit (.nat m)), some (Val.lit (.nat n)), some t0, some t1 =>
        if m = n then 1 + valCommonPrefixMeasure cKey t0 t1 else 0
      | _, _, _, _ => 0
    else 0
  | _, _ => 0
termination_by v0 _ => sizeOf v0
decreasing_by
  have hlt := List.sizeOf_lt_of_mem (List.mem_of_getElem? ht0)
  simp only [Val.ctor.sizeOf_spec]
  omega

theorem valCommonPrefixMeasure_firByteList {cNil cCons : CtorInfo} (hne : cNil.key ≠ cCons.key) :
    ∀ (sa sb : List UInt8),
      valCommonPrefixMeasure cCons.key (firByteList cNil cCons sa) (firByteList cNil cCons sb) =
        KernelPrimSpec.bytesCommonPrefixLen sa sb
  | [], [] => by
    rw [firByteList, valCommonPrefixMeasure]
    simp [hne, KernelPrimSpec.bytesCommonPrefixLen]
  | [], _ :: _ => by
    rw [firByteList, firByteList, valCommonPrefixMeasure]
    simp [hne, KernelPrimSpec.bytesCommonPrefixLen]
  | _ :: _, [] => by
    rw [firByteList, firByteList, valCommonPrefixMeasure]
    simp [hne, KernelPrimSpec.bytesCommonPrefixLen]
  | a :: sa, b :: sb => by
    rw [firByteList, firByteList, valCommonPrefixMeasure, KernelPrimSpec.bytesCommonPrefixLen]
    simp only [and_self, ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte, valCommonPrefixMeasure_firByteList hne sa sb]
      omega
    · have hneNat : a.toNat ≠ b.toNat := fun h =>
        hab (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
      simp only [hab, hneNat, ↓reduceIte]

/-- Exact UTF-8 codepoint decode step measure on a `Fir.Val` byte-list spine (matches
`utf8DecodeSteps` on `firByteList`s). -/
def valUtf8DecodeSteps (cKey : IxCC.Key.CtorKey) : Val → Nat
  | .ctor c0 fs0 =>
    if c0.key = cKey then
      match fs0[0]?, _ht0 : fs0[1]? with
      | some (Val.lit (.nat n0)), some t0 =>
        if Nat.blt n0 128 then
          valUtf8DecodeSteps cKey t0 + 1
        else if Nat.blt n0 224 then
          match t0 with
          | .ctor c1 fs1 =>
            if c1.key = cKey then
              match _ht1 : fs1[1]? with
              | some t1 => valUtf8DecodeSteps cKey t1 + 1
              | none => 0
            else 0
          | _ => 0
        else if Nat.blt n0 240 then
          match t0 with
          | .ctor c1 fs1 =>
            if c1.key = cKey then
              match _ht1 : fs1[1]? with
              | some (Val.ctor c2 fs2) =>
                if c2.key = cKey then
                  match _ht2 : fs2[1]? with
                  | some t2 => valUtf8DecodeSteps cKey t2 + 1
                  | none => 0
                else 0
              | _ => 0
            else 0
          | _ => 0
        else
          match t0 with
          | .ctor c1 fs1 =>
            if c1.key = cKey then
              match _ht1 : fs1[1]? with
              | some (Val.ctor c2 fs2) =>
                if c2.key = cKey then
                  match _ht2 : fs2[1]? with
                  | some (Val.ctor c3 fs3) =>
                    if c3.key = cKey then
                      match _ht3 : fs3[1]? with
                      | some t3 => valUtf8DecodeSteps cKey t3 + 1
                      | none => 0
                    else 0
                  | _ => 0
                else 0
              | _ => 0
            else 0
          | _ => 0
      | _, _ => 0
    else 0
  | _ => 0
termination_by v => sizeOf v
decreasing_by
  · have hlt := List.sizeOf_lt_of_mem (List.mem_of_getElem? _ht0)
    simp only [Val.ctor.sizeOf_spec]; omega
  · have hlt0 := List.sizeOf_lt_of_mem (List.mem_of_getElem? _ht0)
    have hlt1 := List.sizeOf_lt_of_mem (List.mem_of_getElem? _ht1)
    simp only [Val.ctor.sizeOf_spec] at hlt0 ⊢; omega
  · have hlt0 := List.sizeOf_lt_of_mem (List.mem_of_getElem? _ht0)
    have hlt1 := List.sizeOf_lt_of_mem (List.mem_of_getElem? _ht1)
    have hlt2 := List.sizeOf_lt_of_mem (List.mem_of_getElem? _ht2)
    simp only [Val.ctor.sizeOf_spec] at hlt0 hlt1 ⊢; omega
  · have hlt0 := List.sizeOf_lt_of_mem (List.mem_of_getElem? _ht0)
    have hlt1 := List.sizeOf_lt_of_mem (List.mem_of_getElem? _ht1)
    have hlt2 := List.sizeOf_lt_of_mem (List.mem_of_getElem? _ht2)
    have hlt3 := List.sizeOf_lt_of_mem (List.mem_of_getElem? _ht3)
    simp only [Val.ctor.sizeOf_spec] at hlt0 hlt1 hlt2 ⊢; omega

theorem valUtf8DecodeSteps_firByteList {cNil cCons : CtorInfo} (hne : cNil.key ≠ cCons.key) :
    ∀ bs : List UInt8,
      valUtf8DecodeSteps cCons.key (firByteList cNil cCons bs) = utf8DecodeSteps bs
  | [] => by
    rw [firByteList, valUtf8DecodeSteps]
    unfold utf8DecodeSteps
    simp [hne]
  | b0 :: rest => by
    rw [firByteList, valUtf8DecodeSteps]
    conv => rhs; unfold utf8DecodeSteps
    simp only [↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
    cases h128 : Nat.blt b0.toNat 128 with
    | true =>
      simp only [↓reduceIte]
      rw [valUtf8DecodeSteps_firByteList hne rest]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases h224 : Nat.blt b0.toNat 224 with
      | true =>
        simp only [↓reduceIte]
        cases rest with
        | nil => rw [firByteList]; simp [hne]
        | cons b1 rest1 =>
          rw [firByteList]
          simp only [↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero]
          rw [valUtf8DecodeSteps_firByteList hne rest1]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases h240 : Nat.blt b0.toNat 240 with
        | true =>
          simp only [↓reduceIte]
          cases rest with
          | nil => rw [firByteList]; simp [hne]
          | cons b1 rest1 =>
            rw [firByteList]
            simp only [↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero]
            cases rest1 with
            | nil => rw [firByteList]; simp [hne]
            | cons b2 rest2 =>
              rw [firByteList]
              simp only [↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero]
              rw [valUtf8DecodeSteps_firByteList hne rest2]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases rest with
          | nil => rw [firByteList]; simp [hne]
          | cons b1 rest1 =>
            rw [firByteList]
            simp only [↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero]
            cases rest1 with
            | nil => rw [firByteList]; simp [hne]
            | cons b2 rest2 =>
              rw [firByteList]
              simp only [↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero]
              cases rest2 with
              | nil => rw [firByteList]; simp [hne]
              | cons b3 rest3 =>
                rw [firByteList]
                simp only [↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero]
                rw [valUtf8DecodeSteps_firByteList hne rest3]


private theorem valCommonPrefixMeasure_step {cKey : IxCC.Key.CtorKey}
    {c0 c1 : CtorInfo} {fs0 fs1 : List Val} {m n : Nat} {t0 t1 : Val}
    (hk0 : c0.key = cKey) (hk1 : c1.key = cKey)
    (h0 : fs0[0]? = some (.lit (.nat m))) (h1 : fs1[0]? = some (.lit (.nat n)))
    (ht0 : fs0[1]? = some t0) (ht1 : fs1[1]? = some t1) (hmn : m = n) :
    valCommonPrefixMeasure cKey (.ctor c0 fs0) (.ctor c1 fs1) =
      1 + valCommonPrefixMeasure cKey t0 t1 := by
  subst hmn
  conv => lhs; rw [valCommonPrefixMeasure]
  simp only [hk0, hk1, and_self, ↓reduceIte]
  split
  · next m1 n1 t01 t11 heq1 heq2 heq3 heq4 =>
    rw [h0] at heq1; rw [h1] at heq2; rw [ht0] at heq3; rw [ht1] at heq4
    cases heq1; cases heq2; cases heq3; cases heq4
    simp only [↓reduceIte]
  · next hne =>
    exfalso; exact hne m m t0 t1 h0 h1 ht0 ht1

private theorem valUtf8DecodeSteps_step1 {cKey : IxCC.Key.CtorKey}
    {c0 : CtorInfo} {fs0 : List Val} {n0 : Nat} {t0 : Val}
    (hk0 : c0.key = cKey) (h0 : fs0[0]? = some (.lit (.nat n0))) (ht0 : fs0[1]? = some t0)
    (h128 : Nat.blt n0 128 = true) :
    valUtf8DecodeSteps cKey (.ctor c0 fs0) = valUtf8DecodeSteps cKey t0 + 1 := by
  conv => lhs; rw [valUtf8DecodeSteps]
  simp only [hk0, ↓reduceIte]
  split
  · next n0_ t0_ heq0 heqt0 =>
    rw [h0] at heq0; rw [ht0] at heqt0
    cases heq0; cases heqt0
    simp only [h128, ↓reduceIte]
  · next hne => exfalso; exact hne n0 t0 h0 ht0

private theorem valUtf8DecodeSteps_step2 {cKey : IxCC.Key.CtorKey}
    {c0 c1 : CtorInfo} {fs0 fs1 : List Val} {n0 : Nat} {t1 : Val}
    (hk0 : c0.key = cKey) (h0 : fs0[0]? = some (.lit (.nat n0)))
    (ht0 : fs0[1]? = some (.ctor c1 fs1)) (hk1 : c1.key = cKey) (ht1 : fs1[1]? = some t1)
    (h128 : Nat.blt n0 128 = false) (h224 : Nat.blt n0 224 = true) :
    valUtf8DecodeSteps cKey (.ctor c0 fs0) = valUtf8DecodeSteps cKey t1 + 1 := by
  conv => lhs; rw [valUtf8DecodeSteps]
  simp only [hk0, ↓reduceIte]
  split
  · next n0_ t0_ heq0 heqt0 =>
    rw [h0] at heq0; rw [ht0] at heqt0
    cases heq0; cases heqt0
    simp only [h128, h224, Bool.false_eq_true, ↓reduceIte, hk1]
    split
    · next t1_ heqt1 => rw [ht1] at heqt1; cases heqt1; rfl
    · next heq => rw [ht1] at heq; cases heq
  · next hne => exfalso; exact hne n0 (.ctor c1 fs1) h0 ht0

private theorem valUtf8DecodeSteps_step3 {cKey : IxCC.Key.CtorKey}
    {c0 c1 c2 : CtorInfo} {fs0 fs1 fs2 : List Val} {n0 : Nat} {t2 : Val}
    (hk0 : c0.key = cKey) (h0 : fs0[0]? = some (.lit (.nat n0)))
    (ht0 : fs0[1]? = some (.ctor c1 fs1)) (hk1 : c1.key = cKey)
    (ht1 : fs1[1]? = some (.ctor c2 fs2)) (hk2 : c2.key = cKey) (ht2 : fs2[1]? = some t2)
    (h128 : Nat.blt n0 128 = false) (h224 : Nat.blt n0 224 = false) (h240 : Nat.blt n0 240 = true) :
    valUtf8DecodeSteps cKey (.ctor c0 fs0) = valUtf8DecodeSteps cKey t2 + 1 := by
  conv => lhs; rw [valUtf8DecodeSteps]
  simp only [hk0, ↓reduceIte]
  split
  · next n0_ t0_ heq0 heqt0 =>
    rw [h0] at heq0; rw [ht0] at heqt0
    cases heq0; cases heqt0
    simp only [h128, h224, h240, Bool.false_eq_true, ↓reduceIte, hk1]
    split
    · next c2_ fs2_ heqt1 =>
      rw [ht1] at heqt1; cases heqt1
      simp only [hk2, ↓reduceIte]
      split
      · next t2_ heqt2 => rw [ht2] at heqt2; cases heqt2; rfl
      · next heq => rw [ht2] at heq; cases heq
    · next hne => exfalso; exact hne c2 fs2 ht1
  · next hne => exfalso; exact hne n0 (.ctor c1 fs1) h0 ht0

private theorem valUtf8DecodeSteps_step4 {cKey : IxCC.Key.CtorKey}
    {c0 c1 c2 c3 : CtorInfo} {fs0 fs1 fs2 fs3 : List Val} {n0 : Nat} {t3 : Val}
    (hk0 : c0.key = cKey) (h0 : fs0[0]? = some (.lit (.nat n0)))
    (ht0 : fs0[1]? = some (.ctor c1 fs1)) (hk1 : c1.key = cKey)
    (ht1 : fs1[1]? = some (.ctor c2 fs2)) (hk2 : c2.key = cKey)
    (ht2 : fs2[1]? = some (.ctor c3 fs3)) (hk3 : c3.key = cKey) (ht3 : fs3[1]? = some t3)
    (h128 : Nat.blt n0 128 = false) (h224 : Nat.blt n0 224 = false) (h240 : Nat.blt n0 240 = false) :
    valUtf8DecodeSteps cKey (.ctor c0 fs0) = valUtf8DecodeSteps cKey t3 + 1 := by
  conv => lhs; rw [valUtf8DecodeSteps]
  simp only [hk0, ↓reduceIte]
  split
  · next n0_ t0_ heq0 heqt0 =>
    rw [h0] at heq0; rw [ht0] at heqt0
    cases heq0; cases heqt0
    simp only [h128, h224, h240, Bool.false_eq_true, ↓reduceIte, hk1]
    split
    · next c2_ fs2_ heqt1 =>
      rw [ht1] at heqt1; cases heqt1
      simp only [hk2, ↓reduceIte]
      split
      · next c3_ fs3_ heqt2 =>
        rw [ht2] at heqt2; cases heqt2
        simp only [hk3, ↓reduceIte]
        split
        · next t3_ heqt3 => rw [ht3] at heqt3; cases heqt3; rfl
        · next heq => rw [ht3] at heq; cases heq
      · next hne => exfalso; exact hne c3 fs3 ht2
    · next hne => exfalso; exact hne c2 fs2 ht1
  · next hne => exfalso; exact hne n0 (.ctor c1 fs1) h0 ht0

private theorem asCtor_concreteKnown (v : Val) :
    v.asCtor concretePrim19Program.known =
      match v with
      | .ctor c fs => some (c.key, fs)
      | _ => none := by
  cases v with
  | ctor c fs => rfl
  | erased => rfl
  | lit l =>
    cases l with
    | str _ => rfl
    | nat n => cases n <;> rfl

private theorem firEval_case_nilCons_inv {k : Nat} {ρ : Env} {J : List IxCC.Fir.JEntry}
    {x : IxCC.Fir.Var} {cN cC : Code} {v w : Val}
    (hx : ρ.get? x = some v)
    (hev : IxCC.Fir.eval concretePrim19Program k ρ J
      (.case x [.mk concreteCNil.key cN, .mk concreteCCons.key cC] none) = .ok w) :
    (∃ c fs, v = .ctor c fs ∧ c.key = concreteCNil.key ∧
      IxCC.Fir.eval concretePrim19Program k ρ J cN = .ok w) ∨
    (∃ c fs, v = .ctor c fs ∧ c.key = concreteCCons.key ∧
      IxCC.Fir.eval concretePrim19Program k ρ J cC = .ok w) := by
  rw [IxCC.Fir.eval_case, hx, IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok,
      asCtor_concreteKnown] at hev
  cases v with
  | lit _ | erased => cases hev
  | ctor c fs =>
    dsimp only at hev
    rw [IxCC.Fir.evalAlts_cons] at hev
    by_cases hN : concreteCNil.key = c.key
    · simp only [hN, ↓reduceIte] at hev
      exact Or.inl ⟨c, fs, rfl, hN.symm, hev⟩
    · simp only [hN, ↓reduceIte] at hev
      rw [IxCC.Fir.evalAlts_cons] at hev
      by_cases hC : concreteCCons.key = c.key
      · simp only [hC, ↓reduceIte] at hev
        exact Or.inr ⟨c, fs, rfl, hC.symm, hev⟩
      · simp only [hC, ↓reduceIte] at hev
        rw [IxCC.Fir.evalAlts_nil] at hev
        cases hev

private theorem firEval_case_nil_key {k : Nat} {ρ : Env} {J : List IxCC.Fir.JEntry}
    {x : IxCC.Fir.Var} {cN cC : Code} {c : CtorInfo} {fs : List Val}
    (hx : ρ.get? x = some (.ctor c fs)) (hkey : c.key = concreteCNil.key) :
    IxCC.Fir.eval concretePrim19Program k ρ J
      (.case x [.mk concreteCNil.key cN, .mk concreteCCons.key cC] none) =
      IxCC.Fir.eval concretePrim19Program k ρ J cN := by
  rw [IxCC.Fir.eval_case, hx, IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok,
      asCtor_concreteKnown]
  dsimp only
  rw [IxCC.Fir.evalAlts_cons]
  simp only [hkey, ↓reduceIte]

private theorem firEval_case_cons_key {k : Nat} {ρ : Env} {J : List IxCC.Fir.JEntry}
    {x : IxCC.Fir.Var} {cN cC : Code} {c : CtorInfo} {fs : List Val}
    (hx : ρ.get? x = some (.ctor c fs)) (hkey : c.key = concreteCCons.key) :
    IxCC.Fir.eval concretePrim19Program k ρ J
      (.case x [.mk concreteCNil.key cN, .mk concreteCCons.key cC] none) =
      IxCC.Fir.eval concretePrim19Program k ρ J cC := by
  have hne : concreteCNil.key ≠ c.key := by rw [hkey]; decide
  rw [IxCC.Fir.eval_case, hx, IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok,
      asCtor_concreteKnown]
  dsimp only
  rw [IxCC.Fir.evalAlts_cons]
  simp only [hne, ↓reduceIte]
  rw [IxCC.Fir.evalAlts_cons]
  simp only [hkey, ↓reduceIte]

private theorem firEval_bind_proj_cons_inv {k : Nat} {ρ : Env} {J : List IxCC.Fir.JEntry}
    {x y : IxCC.Fir.Var} {i : Nat} {c' : Code} {c : CtorInfo} {fs : List Val} {w : Val}
    (hy : ρ.get? y = some (.ctor c fs)) (hck : c.key = concreteCCons.key)
    (hev : IxCC.Fir.eval concretePrim19Program k ρ J
      (.bind x (.proj y concreteCCons.key i) c') = .ok w) :
    ∃ v, fs[i]? = some v ∧ IxCC.Fir.eval concretePrim19Program k (ρ.insert x v) J c' = .ok w := by
  rw [IxCC.Fir.eval_bind_proj, IxCC.Fir.evalRhs_proj, hy, IxCC.Sem.Result.ofOption,
      IxCC.Sem.Result.bind_ok, IxCC.Fir.projVal, asCtor_concreteKnown] at hev
  dsimp only at hev
  simp only [hck, ↓reduceIte] at hev
  cases hfi : fs[i]? with
  | none => rw [hfi] at hev; cases hev
  | some v =>
    rw [hfi, IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok] at hev
    exact ⟨v, rfl, hev⟩

private theorem firEval_bind_natPrim2_inv {k : Nat} {ρ : Env} {J : List IxCC.Fir.JEntry}
    {x : IxCC.Fir.Var} {op : IxCC.Lam.Prim} {a b : Arg} {c' : Code} {va vb w : Val}
    (ha : a.eval ρ = some va) (hb : b.eval ρ = some vb)
    (hop : ∀ p, op ≠ .arr p)
    (hev : IxCC.Fir.eval concretePrim19Program k ρ J (.bind x (.prim op [a, b]) c') = .ok w) :
    ∃ m n : Nat, va = .lit (.nat m) ∧ vb = .lit (.nat n) := by
  rw [IxCC.Fir.eval_bind_prim, IxCC.Fir.evalRhs_prim] at hev
  have hargs : IxCC.Fir.evalArgs ρ [a, b] = some [va, vb] := by
    simp [IxCC.Fir.evalArgs, ha, hb]
  rw [hargs, IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok] at hev
  have hNonNat : IxCC.Fir.natArgs [va, vb] = none → False := fun hnn => by
    unfold IxCC.Fir.primResult at hev
    rw [hnn] at hev
    cases op with
    | arr p => exact hop p rfl
    | _ => simp [IxCC.Fir.arrResult] at hev; cases hev
  cases va with
  | ctor _ _ | erased => exact absurd rfl hNonNat
  | lit l0 =>
    cases l0 with
    | str _ => exact absurd rfl hNonNat
    | nat m =>
      cases vb with
      | ctor _ _ | erased => exact absurd rfl hNonNat
      | lit l1 =>
        cases l1 with
        | str _ => exact absurd rfl hNonNat
        | nat n => exact ⟨m, n, rfl, rfl⟩

private theorem concretePrim19Program_compress_strEq_aux :
    ∀ (kAny : Nat) (v0 v1 w : Val),
      IxCC.Fir.run concretePrim19Program kAny 17 [v0, v1] = .ok w →
      IxCC.Fir.run concretePrim19Program
        (valCommonPrefixMeasure concreteCCons.key v0 v1 + 1) 17 [v0, v1] = .ok w
  | 0, _, _, _, h => by
    have hfun : concretePrim19Program.fun? 17 =
        some (mkConcreteFun 17 [(0, .obj), (1, .obj)]
          (firCodeStrEq 17 concreteCNil concreteCCons concreteCFalse concreteCTrue)) := by rfl
    rw [IxCC.Fir.run_eq, IxCC.Fir.evalCall_of _ _ hfun] at h
    simp [IxCC.Fir.callFun, mkConcreteFun] at h
  | k' + 1, v0, v1, w, h => by
    have hfun : concretePrim19Program.fun? 17 =
        some (mkConcreteFun 17 [(0, .obj), (1, .obj)]
          (firCodeStrEq 17 concreteCNil concreteCCons concreteCFalse concreteCTrue)) := by rfl
    have hp := concretePrim19Program_boolPins
    rw [firRun_unfold hfun rfl] at h ⊢
    dsimp only [mkConcreteFun, List.map, IxCC.Fir.bindAll, firCodeStrEq] at h ⊢
    rcases firEval_case_nilCons_inv (v := v0) (by simp [IxCC.Src.NatMap.get?_insert]) h with
      ⟨c0, fs0, rfl, hk0, hN0⟩ | ⟨c0, fs0, rfl, hk0, hC0⟩
    · rw [firEval_case_nil_key (by simp [IxCC.Src.NatMap.get?_insert]; rfl) hk0]
      rcases firEval_case_nilCons_inv (v := v1) (by simp [IxCC.Src.NatMap.get?_insert]) hN0 with
        ⟨c1, fs1, rfl, hk1, hN1⟩ | ⟨c1, fs1, rfl, hk1, hC1⟩
      · rw [firEval_case_nil_key (by simp [IxCC.Src.NatMap.get?_insert]; rfl) hk1]
        rw [firEval_bind_ctor (vs := []) rfl rfl, IxCC.Fir.eval_ret] at hN1 ⊢
        exact hN1
      · rw [firEval_case_cons_key (by simp [IxCC.Src.NatMap.get?_insert]; rfl) hk1]
        rw [firEval_bind_ctor (vs := []) rfl rfl, IxCC.Fir.eval_ret] at hC1 ⊢
        exact hC1
    · rw [firEval_case_cons_key (by simp [IxCC.Src.NatMap.get?_insert]; rfl) hk0]
      rcases firEval_case_nilCons_inv (v := v1) (by simp [IxCC.Src.NatMap.get?_insert]) hC0 with
        ⟨c1, fs1, rfl, hk1, hN1⟩ | ⟨c1, fs1, rfl, hk1, hC1⟩
      · rw [firEval_case_nil_key (by simp [IxCC.Src.NatMap.get?_insert]; rfl) hk1]
        rw [firEval_bind_ctor (vs := []) rfl rfl, IxCC.Fir.eval_ret] at hN1 ⊢
        exact hN1
      · rw [firEval_case_cons_key (by simp [IxCC.Src.NatMap.get?_insert]; rfl) hk1]
        obtain ⟨hd0, hfs0_0, h1⟩ := firEval_bind_proj_cons_inv
          (by simp [IxCC.Src.NatMap.get?_insert]; rfl) hk0 hC1
        rw [firEval_bind_proj (by simp [IxCC.Src.NatMap.get?_insert]) hk0 hfs0_0]
        obtain ⟨hd1, hfs1_0, h2⟩ := firEval_bind_proj_cons_inv
          (by simp [IxCC.Src.NatMap.get?_insert]; rfl) hk1 h1
        rw [firEval_bind_proj (by simp [IxCC.Src.NatMap.get?_insert]) hk1 hfs1_0]
        obtain ⟨m, n, rfl, rfl⟩ := firEval_bind_natPrim2_inv (va := hd0) (vb := hd1)
          (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert])
          (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) (by intro _ hc; cases hc) h2
        rw [firEval_bind_prim (evalRhs_natBeq hp (m := m) (n := n)
              (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert])
              (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]))] at h2 ⊢
        rw [firEval_case_bool (b := Nat.beq m n) hp
              (by simp [IxCC.Src.NatMap.get?_insert_self])] at h2 ⊢
        cases hbeq : Nat.beq m n with
        | false =>
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
          rw [firEval_bind_ctor (vs := []) rfl rfl, IxCC.Fir.eval_ret] at h2 ⊢
          exact h2
        | true =>
          have hmn : m = n := Nat.eq_of_beq_eq_true hbeq
          simp only [hbeq, ↓reduceIte] at h2 ⊢
          obtain ⟨t0, hfs0_1, h3⟩ := firEval_bind_proj_cons_inv
            (by simp [IxCC.Src.NatMap.get?_insert]; rfl) hk0 h2
          rw [firEval_bind_proj (by simp [IxCC.Src.NatMap.get?_insert]) hk0 hfs0_1]
          obtain ⟨t1, hfs1_1, h4⟩ := firEval_bind_proj_cons_inv
            (by simp [IxCC.Src.NatMap.get?_insert]; rfl) hk1 h3
          rw [firEval_bind_proj (by simp [IxCC.Src.NatMap.get?_insert]) hk1 hfs1_1]
          rw [firEval_tcall (vs := [t0, t1])
                (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert])] at h4 ⊢
          have ih := concretePrim19Program_compress_strEq_aux k' t0 t1 w h4
          have hMeas : valCommonPrefixMeasure concreteCCons.key (.ctor c0 fs0) (.ctor c1 fs1) =
              1 + valCommonPrefixMeasure concreteCCons.key t0 t1 :=
            valCommonPrefixMeasure_step hk0 hk1 hfs0_0 hfs1_0 hfs0_1 hfs1_1 hmn
          rw [hMeas, Nat.add_comm 1]
          exact ih

theorem concretePrim19Program_compress_strEq {kAny : Nat} {args : List Val} {w : Val}
    (h : IxCC.Fir.run concretePrimBytesFirProg kAny 17 args = .ok w) :
    IxCC.Fir.run concretePrimBytesFirProg
      (valCommonPrefixMeasure concreteCCons.key (args.getD 0 .erased) (args.getD 1 .erased) + 1)
      17 args = .ok w := by
  have hfun : concretePrim19Program.fun? 17 =
      some (mkConcreteFun 17 [(0, .obj), (1, .obj)]
        (firCodeStrEq 17 concreteCNil concreteCCons concreteCFalse concreteCTrue)) := by rfl
  cases args with
  | nil =>
    rw [IxCC.Fir.run_eq, IxCC.Fir.evalCall_of _ _ hfun] at h
    simp [IxCC.Fir.callFun, mkConcreteFun] at h
  | cons v0 rest =>
    cases rest with
    | nil =>
      rw [IxCC.Fir.run_eq, IxCC.Fir.evalCall_of _ _ hfun] at h
      simp [IxCC.Fir.callFun, mkConcreteFun] at h
    | cons v1 rest2 =>
      cases rest2 with
      | cons _ _ =>
        rw [IxCC.Fir.run_eq, IxCC.Fir.evalCall_of _ _ hfun] at h
        simp [IxCC.Fir.callFun, mkConcreteFun] at h
      | nil =>
        exact concretePrim19Program_compress_strEq_aux kAny v0 v1 w h

private theorem concretePrim19Program_compress_strLastCharLoop (ρj : Env) (restJ : List IxCC.Fir.JEntry) :
    ∀ (kAny : Nat) (vPrev vBs w : Val),
      IxCC.Fir.eval concretePrim19Program kAny
          (IxCC.Fir.bindAll ρj [1, 2] [vPrev, vBs])
          ({ id := 0, charged := true, env := ρj, params := [1, 2],
             body := firCodeStrLastCharLoop concreteCNil concreteCCons concreteCFalse concreteCTrue,
             isRec := true } :: restJ)
          (firCodeStrLastCharLoop concreteCNil concreteCCons concreteCFalse concreteCTrue) = .ok w →
      IxCC.Fir.eval concretePrim19Program (valUtf8DecodeSteps concreteCCons.key vBs)
          (IxCC.Fir.bindAll ρj [1, 2] [vPrev, vBs])
          ({ id := 0, charged := true, env := ρj, params := [1, 2],
             body := firCodeStrLastCharLoop concreteCNil concreteCCons concreteCFalse concreteCTrue,
             isRec := true } :: restJ)
          (firCodeStrLastCharLoop concreteCNil concreteCCons concreteCFalse concreteCTrue) = .ok w := by
  intro kAny
  induction kAny using Nat.strongRecOn with
  | _ kAny ihK =>
    intro vPrev vBs w h
    have hp := concretePrim19Program_boolPins
    dsimp only [IxCC.Fir.bindAll] at h ⊢
    conv at h => lhs; arg 5; unfold firCodeStrLastCharLoop
    conv => lhs; arg 5; unfold firCodeStrLastCharLoop
    rcases firEval_case_nilCons_inv (v := vBs) (by simp [IxCC.Src.NatMap.get?_insert_self]) h with
      ⟨c0, fs0, rfl, hk0, hN0⟩ | ⟨c0, fs0, rfl, hk0, hC0⟩
    · rw [firEval_case_nil_key (by simp [IxCC.Src.NatMap.get?_insert_self]; rfl) hk0]
      rw [IxCC.Fir.eval_ret] at hN0 ⊢; exact hN0
    · rw [firEval_case_cons_key (by simp [IxCC.Src.NatMap.get?_insert_self]; rfl) hk0]
      obtain ⟨hd0, hfs0_0, h1⟩ := firEval_bind_proj_cons_inv
        (by simp [IxCC.Src.NatMap.get?_insert]; rfl) hk0 hC0
      rw [firEval_bind_proj (by simp [IxCC.Src.NatMap.get?_insert]) hk0 hfs0_0]
      obtain ⟨t0, hfs0_1, h2⟩ := firEval_bind_proj_cons_inv
        (by simp [IxCC.Src.NatMap.get?_insert]; rfl) hk0 h1
      rw [firEval_bind_proj (by simp [IxCC.Src.NatMap.get?_insert]) hk0 hfs0_1]
      obtain ⟨n0, _, rfl, _⟩ := firEval_bind_natPrim2_inv (va := hd0) (vb := .lit (.nat 128))
        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl (by intro _ hc; cases hc) h2
      rw [firEval_bind_prim (evalRhs_natBlt hp (m := n0) (n := 128)
            (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)] at h2 ⊢
      rw [firEval_case_bool (b := Nat.blt n0 128) hp
            (by simp [IxCC.Src.NatMap.get?_insert_self])] at h2 ⊢
      cases h128 : Nat.blt n0 128 with
      | true =>
        simp only [h128, ↓reduceIte] at h2 ⊢
        have hSteps : valUtf8DecodeSteps concreteCCons.key (.ctor c0 fs0) =
            valUtf8DecodeSteps concreteCCons.key t0 + 1 :=
          valUtf8DecodeSteps_step1 hk0 hfs0_0 hfs0_1 h128
        rw [hSteps]
        cases kAny with
        | zero =>
          rw [IxCC.Fir.eval_jmp] at h2
          simp [IxCC.Fir.lookupJ, IxCC.Fir.evalArgs, Arg.eval,
            IxCC.Src.NatMap.get?_insert, IxCC.Fir.jumpTo] at h2; cases h2
        | succ k' =>
          rw [firEval_jmp_head_rec_charged (vs := [.lit (.nat n0), t0])
                (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl] at h2 ⊢
          exact ihK k' (Nat.lt_succ_self k') (.lit (.nat n0)) t0 w h2
      | false =>
        simp only [h128, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
        rw [firEval_bind_prim (evalRhs_natBlt hp (m := n0) (n := 224)
              (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)] at h2 ⊢
        rw [firEval_case_bool (b := Nat.blt n0 224) hp
              (by simp [IxCC.Src.NatMap.get?_insert_self])] at h2 ⊢
        cases h224 : Nat.blt n0 224 with
        | true =>
          simp only [h224, ↓reduceIte] at h2 ⊢
          rcases firEval_case_nilCons_inv (v := t0) (by simp [IxCC.Src.NatMap.get?_insert]) h2 with
            ⟨c1, fs1, rfl, hk1, hN1⟩ | ⟨c1, fs1, rfl, hk1, hC1⟩
          · rw [firEval_case_nil_key (by simp [IxCC.Src.NatMap.get?_insert]; rfl) hk1]
            rw [IxCC.Fir.eval_ret] at hN1 ⊢; exact hN1
          · rw [firEval_case_cons_key (by simp [IxCC.Src.NatMap.get?_insert]; rfl) hk1]
            obtain ⟨hd1, hfs1_0, h3⟩ := firEval_bind_proj_cons_inv
              (by simp [IxCC.Src.NatMap.get?_insert]; rfl) hk1 hC1
            rw [firEval_bind_proj (by simp [IxCC.Src.NatMap.get?_insert]) hk1 hfs1_0]
            obtain ⟨t1, hfs1_1, h4⟩ := firEval_bind_proj_cons_inv
              (by simp [IxCC.Src.NatMap.get?_insert]; rfl) hk1 h3
            rw [firEval_bind_proj (by simp [IxCC.Src.NatMap.get?_insert]) hk1 hfs1_1]
            rw [firEval_bind_prim (evalRhs_natSub (m := n0) (n := 192)
                  (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)] at h4 ⊢
            rw [firEval_bind_prim (evalRhs_natMul (m := n0 - 192) (n := 64)
                  (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)] at h4 ⊢
            obtain ⟨n1, _, rfl, _⟩ := firEval_bind_natPrim2_inv (va := hd1) (vb := .lit (.nat 128))
              (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl (by intro _ hc; cases hc) h4
            rw [firEval_bind_prim (evalRhs_natSub (m := n1) (n := 128)
                  (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)] at h4 ⊢
            rw [firEval_bind_prim (evalRhs_natAdd (m := (n0 - 192) * 64) (n := n1 - 128)
                  (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert])
                  (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]))] at h4 ⊢
            have hSteps : valUtf8DecodeSteps concreteCCons.key (.ctor c0 fs0) =
                valUtf8DecodeSteps concreteCCons.key t1 + 1 :=
              valUtf8DecodeSteps_step2 hk0 hfs0_0 hfs0_1 hk1 hfs1_1 h128 h224
            rw [hSteps]
            cases kAny with
            | zero =>
              rw [IxCC.Fir.eval_jmp] at h4
              simp [IxCC.Fir.lookupJ, IxCC.Fir.evalArgs, Arg.eval,
                IxCC.Src.NatMap.get?_insert, IxCC.Fir.jumpTo] at h4; cases h4
            | succ k' =>
              rw [firEval_jmp_head_rec_charged
                    (vs := [.lit (.nat ((n0 - 192) * 64 + (n1 - 128))), t1])
                    (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl] at h4 ⊢
              exact ihK k' (Nat.lt_succ_self k') _ t1 w h4
        | false =>
          simp only [h224, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
          rw [firEval_bind_prim (evalRhs_natBlt hp (m := n0) (n := 240)
                (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)] at h2 ⊢
          rw [firEval_case_bool (b := Nat.blt n0 240) hp
                (by simp [IxCC.Src.NatMap.get?_insert_self])] at h2 ⊢
          cases h240 : Nat.blt n0 240 with
          | true =>
            simp only [h240, ↓reduceIte] at h2 ⊢
            rcases firEval_case_nilCons_inv (v := t0) (by simp [IxCC.Src.NatMap.get?_insert]) h2 with
              ⟨c1, fs1, rfl, hk1, hN1⟩ | ⟨c1, fs1, rfl, hk1, hC1⟩
            · rw [firEval_case_nil_key (by simp [IxCC.Src.NatMap.get?_insert]; rfl) hk1]
              rw [IxCC.Fir.eval_ret] at hN1 ⊢; exact hN1
            · rw [firEval_case_cons_key (by simp [IxCC.Src.NatMap.get?_insert]; rfl) hk1]
              obtain ⟨hd1, hfs1_0, h3⟩ := firEval_bind_proj_cons_inv
                (by simp [IxCC.Src.NatMap.get?_insert]; rfl) hk1 hC1
              rw [firEval_bind_proj (by simp [IxCC.Src.NatMap.get?_insert]) hk1 hfs1_0]
              obtain ⟨t1, hfs1_1, h4⟩ := firEval_bind_proj_cons_inv
                (by simp [IxCC.Src.NatMap.get?_insert]; rfl) hk1 h3
              rw [firEval_bind_proj (by simp [IxCC.Src.NatMap.get?_insert]) hk1 hfs1_1]
              rcases firEval_case_nilCons_inv (v := t1) (by simp [IxCC.Src.NatMap.get?_insert]) h4 with
                ⟨c2, fs2, rfl, hk2, hN2⟩ | ⟨c2, fs2, rfl, hk2, hC2⟩
              · rw [firEval_case_nil_key (by simp [IxCC.Src.NatMap.get?_insert]; rfl) hk2]
                rw [IxCC.Fir.eval_ret] at hN2 ⊢; exact hN2
              · rw [firEval_case_cons_key (by simp [IxCC.Src.NatMap.get?_insert]; rfl) hk2]
                obtain ⟨hd2, hfs2_0, h5⟩ := firEval_bind_proj_cons_inv
                  (by simp [IxCC.Src.NatMap.get?_insert]; rfl) hk2 hC2
                rw [firEval_bind_proj (by simp [IxCC.Src.NatMap.get?_insert]) hk2 hfs2_0]
                obtain ⟨t2, hfs2_1, h6⟩ := firEval_bind_proj_cons_inv
                  (by simp [IxCC.Src.NatMap.get?_insert]; rfl) hk2 h5
                rw [firEval_bind_proj (by simp [IxCC.Src.NatMap.get?_insert]) hk2 hfs2_1]
                rw [firEval_bind_prim (evalRhs_natSub (m := n0) (n := 224)
                      (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)] at h6 ⊢
                rw [firEval_bind_prim (evalRhs_natMul (m := n0 - 224) (n := 4096)
                      (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)] at h6 ⊢
                obtain ⟨n1, _, rfl, _⟩ := firEval_bind_natPrim2_inv (va := hd1) (vb := .lit (.nat 128))
                  (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl (by intro _ hc; cases hc) h6
                rw [firEval_bind_prim (evalRhs_natSub (m := n1) (n := 128)
                      (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)] at h6 ⊢
                rw [firEval_bind_prim (evalRhs_natMul (m := n1 - 128) (n := 64)
                      (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)] at h6 ⊢
                rw [firEval_bind_prim (evalRhs_natAdd (m := (n0 - 224) * 4096) (n := (n1 - 128) * 64)
                      (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert])
                      (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]))] at h6 ⊢
                obtain ⟨n2, _, rfl, _⟩ := firEval_bind_natPrim2_inv (va := hd2) (vb := .lit (.nat 128))
                  (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl (by intro _ hc; cases hc) h6
                rw [firEval_bind_prim (evalRhs_natSub (m := n2) (n := 128)
                      (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)] at h6 ⊢
                rw [firEval_bind_prim (evalRhs_natAdd
                      (m := (n0 - 224) * 4096 + (n1 - 128) * 64) (n := n2 - 128)
                      (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert])
                      (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]))] at h6 ⊢
                have hSteps : valUtf8DecodeSteps concreteCCons.key (.ctor c0 fs0) =
                    valUtf8DecodeSteps concreteCCons.key t2 + 1 :=
                  valUtf8DecodeSteps_step3 hk0 hfs0_0 hfs0_1 hk1 hfs1_1 hk2 hfs2_1 h128 h224 h240
                rw [hSteps]
                cases kAny with
                | zero =>
                  rw [IxCC.Fir.eval_jmp] at h6
                  simp [IxCC.Fir.lookupJ, IxCC.Fir.evalArgs, Arg.eval,
                    IxCC.Src.NatMap.get?_insert, IxCC.Fir.jumpTo] at h6; cases h6
                | succ k' =>
                  rw [firEval_jmp_head_rec_charged
                        (vs := [.lit (.nat ((n0 - 224) * 4096 + (n1 - 128) * 64 + (n2 - 128))), t2])
                        (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl] at h6 ⊢
                  exact ihK k' (Nat.lt_succ_self k') _ t2 w h6
          | false =>
            simp only [h240, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
            rcases firEval_case_nilCons_inv (v := t0) (by simp [IxCC.Src.NatMap.get?_insert]) h2 with
              ⟨c1, fs1, rfl, hk1, hN1⟩ | ⟨c1, fs1, rfl, hk1, hC1⟩
            · rw [firEval_case_nil_key (by simp [IxCC.Src.NatMap.get?_insert]; rfl) hk1]
              rw [IxCC.Fir.eval_ret] at hN1 ⊢; exact hN1
            · rw [firEval_case_cons_key (by simp [IxCC.Src.NatMap.get?_insert]; rfl) hk1]
              obtain ⟨hd1, hfs1_0, h3⟩ := firEval_bind_proj_cons_inv
                (by simp [IxCC.Src.NatMap.get?_insert]; rfl) hk1 hC1
              rw [firEval_bind_proj (by simp [IxCC.Src.NatMap.get?_insert]) hk1 hfs1_0]
              obtain ⟨t1, hfs1_1, h4⟩ := firEval_bind_proj_cons_inv
                (by simp [IxCC.Src.NatMap.get?_insert]; rfl) hk1 h3
              rw [firEval_bind_proj (by simp [IxCC.Src.NatMap.get?_insert]) hk1 hfs1_1]
              rcases firEval_case_nilCons_inv (v := t1) (by simp [IxCC.Src.NatMap.get?_insert]) h4 with
                ⟨c2, fs2, rfl, hk2, hN2⟩ | ⟨c2, fs2, rfl, hk2, hC2⟩
              · rw [firEval_case_nil_key (by simp [IxCC.Src.NatMap.get?_insert]; rfl) hk2]
                rw [IxCC.Fir.eval_ret] at hN2 ⊢; exact hN2
              · rw [firEval_case_cons_key (by simp [IxCC.Src.NatMap.get?_insert]; rfl) hk2]
                obtain ⟨hd2, hfs2_0, h5⟩ := firEval_bind_proj_cons_inv
                  (by simp [IxCC.Src.NatMap.get?_insert]; rfl) hk2 hC2
                rw [firEval_bind_proj (by simp [IxCC.Src.NatMap.get?_insert]) hk2 hfs2_0]
                obtain ⟨t2, hfs2_1, h6⟩ := firEval_bind_proj_cons_inv
                  (by simp [IxCC.Src.NatMap.get?_insert]; rfl) hk2 h5
                rw [firEval_bind_proj (by simp [IxCC.Src.NatMap.get?_insert]) hk2 hfs2_1]
                rcases firEval_case_nilCons_inv (v := t2) (by simp [IxCC.Src.NatMap.get?_insert]) h6 with
                  ⟨c3, fs3, rfl, hk3, hN3⟩ | ⟨c3, fs3, rfl, hk3, hC3⟩
                · rw [firEval_case_nil_key (by simp [IxCC.Src.NatMap.get?_insert]; rfl) hk3]
                  rw [IxCC.Fir.eval_ret] at hN3 ⊢; exact hN3
                · rw [firEval_case_cons_key (by simp [IxCC.Src.NatMap.get?_insert]; rfl) hk3]
                  obtain ⟨hd3, hfs3_0, h7⟩ := firEval_bind_proj_cons_inv
                    (by simp [IxCC.Src.NatMap.get?_insert]; rfl) hk3 hC3
                  rw [firEval_bind_proj (by simp [IxCC.Src.NatMap.get?_insert]) hk3 hfs3_0]
                  obtain ⟨t3, hfs3_1, h8⟩ := firEval_bind_proj_cons_inv
                    (by simp [IxCC.Src.NatMap.get?_insert]; rfl) hk3 h7
                  rw [firEval_bind_proj (by simp [IxCC.Src.NatMap.get?_insert]) hk3 hfs3_1]
                  rw [firEval_bind_prim (evalRhs_natSub (m := n0) (n := 240)
                        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)] at h8 ⊢
                  rw [firEval_bind_prim (evalRhs_natMul (m := n0 - 240) (n := 262144)
                        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)] at h8 ⊢
                  obtain ⟨n1, _, rfl, _⟩ := firEval_bind_natPrim2_inv (va := hd1) (vb := .lit (.nat 128))
                    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl (by intro _ hc; cases hc) h8
                  rw [firEval_bind_prim (evalRhs_natSub (m := n1) (n := 128)
                        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)] at h8 ⊢
                  rw [firEval_bind_prim (evalRhs_natMul (m := n1 - 128) (n := 4096)
                        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)] at h8 ⊢
                  rw [firEval_bind_prim (evalRhs_natAdd (m := (n0 - 240) * 262144) (n := (n1 - 128) * 4096)
                        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert])
                        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]))] at h8 ⊢
                  obtain ⟨n2, _, rfl, _⟩ := firEval_bind_natPrim2_inv (va := hd2) (vb := .lit (.nat 128))
                    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl (by intro _ hc; cases hc) h8
                  rw [firEval_bind_prim (evalRhs_natSub (m := n2) (n := 128)
                        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)] at h8 ⊢
                  rw [firEval_bind_prim (evalRhs_natMul (m := n2 - 128) (n := 64)
                        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)] at h8 ⊢
                  rw [firEval_bind_prim (evalRhs_natAdd
                        (m := (n0 - 240) * 262144 + (n1 - 128) * 4096) (n := (n2 - 128) * 64)
                        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert])
                        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]))] at h8 ⊢
                  obtain ⟨n3, _, rfl, _⟩ := firEval_bind_natPrim2_inv (va := hd3) (vb := .lit (.nat 128))
                    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl (by intro _ hc; cases hc) h8
                  rw [firEval_bind_prim (evalRhs_natSub (m := n3) (n := 128)
                        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)] at h8 ⊢
                  rw [firEval_bind_prim (evalRhs_natAdd
                        (m := (n0 - 240) * 262144 + (n1 - 128) * 4096 + (n2 - 128) * 64) (n := n3 - 128)
                        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert])
                        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]))] at h8 ⊢
                  have hSteps : valUtf8DecodeSteps concreteCCons.key (.ctor c0 fs0) =
                      valUtf8DecodeSteps concreteCCons.key t3 + 1 :=
                    valUtf8DecodeSteps_step4 hk0 hfs0_0 hfs0_1 hk1 hfs1_1 hk2 hfs2_1 hk3 hfs3_1 h128 h224 h240
                  rw [hSteps]
                  cases kAny with
                  | zero =>
                    rw [IxCC.Fir.eval_jmp] at h8
                    simp [IxCC.Fir.lookupJ, IxCC.Fir.evalArgs, Arg.eval,
                      IxCC.Src.NatMap.get?_insert, IxCC.Fir.jumpTo] at h8; cases h8
                  | succ k' =>
                    rw [firEval_jmp_head_rec_charged
                          (vs := [.lit (.nat ((n0 - 240) * 262144 + (n1 - 128) * 4096 + (n2 - 128) * 64 + (n3 - 128))), t3])
                          (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl] at h8 ⊢
                    exact ihK k' (Nat.lt_succ_self k') _ t3 w h8

theorem concretePrim19Program_compress_strLastChar {kAny : Nat} {args : List Val} {w : Val}
    (h : IxCC.Fir.run concretePrimBytesFirProg kAny 18 args = .ok w) :
    IxCC.Fir.run concretePrimBytesFirProg
      (valUtf8DecodeSteps concreteCCons.key (args.getD 0 .erased) + 1)
      18 args = .ok w := by
  have hfun : concretePrim19Program.fun? 18 =
      some (mkConcreteFun 18 [(0, .obj)]
        (firCodeStrLastChar concreteCNil concreteCCons concreteCFalse concreteCTrue)) := by rfl
  cases args with
  | nil =>
    rw [IxCC.Fir.run_eq, IxCC.Fir.evalCall_of _ _ hfun] at h
    simp [IxCC.Fir.callFun, mkConcreteFun] at h
  | cons v0 rest =>
    cases rest with
    | cons _ _ =>
      rw [IxCC.Fir.run_eq, IxCC.Fir.evalCall_of _ _ hfun] at h
      simp [IxCC.Fir.callFun, mkConcreteFun] at h
    | nil =>
      cases kAny with
      | zero =>
        rw [IxCC.Fir.run_eq, IxCC.Fir.evalCall_of _ _ hfun] at h
        simp [IxCC.Fir.callFun, mkConcreteFun] at h
      | succ k' =>
        rw [firRun_unfold hfun rfl] at h ⊢
        dsimp only [mkConcreteFun, List.map, IxCC.Fir.bindAll, firCodeStrLastChar] at h ⊢
        rw [firEval_jp_rec] at h ⊢
        rw [firEval_jmp_head_rec_uncharged (vs := [.lit (.nat 65), v0])
              (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert_self]) rfl] at h ⊢
        exact concretePrim19Program_compress_strLastCharLoop (IxCC.Src.NatMap.leaf.insert 0 v0) [] k' (.lit (.nat 65)) v0 w h

private theorem concretePrim19Program_fun?_none_of_ge {f : Nat} (hf : 19 ≤ f) :
    concretePrim19Program.fun? f = none := by
  dsimp only [IxCC.Fir.Program.fun?, concretePrim19Program]
  rw [IxCC.Src.NatMap.get?_insert_ne _ _ (show f ≠ 18 by omega)]
  rw [IxCC.Src.NatMap.get?_insert_ne _ _ (show f ≠ 17 by omega)]
  rw [IxCC.Src.NatMap.get?_insert_ne _ _ (show f ≠ 16 by omega)]
  rw [IxCC.Src.NatMap.get?_insert_ne _ _ (show f ≠ 15 by omega)]
  rw [IxCC.Src.NatMap.get?_insert_ne _ _ (show f ≠ 14 by omega)]
  rw [IxCC.Src.NatMap.get?_insert_ne _ _ (show f ≠ 13 by omega)]
  rw [IxCC.Src.NatMap.get?_insert_ne _ _ (show f ≠ 12 by omega)]
  rw [IxCC.Src.NatMap.get?_insert_ne _ _ (show f ≠ 11 by omega)]
  rw [IxCC.Src.NatMap.get?_insert_ne _ _ (show f ≠ 10 by omega)]
  rw [IxCC.Src.NatMap.get?_insert_ne _ _ (show f ≠ 9 by omega)]
  rw [IxCC.Src.NatMap.get?_insert_ne _ _ (show f ≠ 8 by omega)]
  rw [IxCC.Src.NatMap.get?_insert_ne _ _ (show f ≠ 7 by omega)]
  rw [IxCC.Src.NatMap.get?_insert_ne _ _ (show f ≠ 6 by omega)]
  rw [IxCC.Src.NatMap.get?_insert_ne _ _ (show f ≠ 5 by omega)]
  rw [IxCC.Src.NatMap.get?_insert_ne _ _ (show f ≠ 4 by omega)]
  rw [IxCC.Src.NatMap.get?_insert_ne _ _ (show f ≠ 3 by omega)]
  rw [IxCC.Src.NatMap.get?_insert_ne _ _ (show f ≠ 2 by omega)]
  rw [IxCC.Src.NatMap.get?_insert_ne _ _ (show f ≠ 1 by omega)]
  rw [IxCC.Src.NatMap.get?_insert_ne _ _ (show f ≠ 0 by omega)]
  rfl

/-- Unified exact Fir call-depth budget covering ALL 19 functions (`0..18`) of
`concretePrimBytesFirProg` (`concretePrim19Program`). -/
def concretePrim19Budget (f : FunId) (args : List Val) : Nat :=
  if f < 15 then 1
  else if f = 15 then
    IxCC.Fir.valMeasure concretePrimBytesFirProg.known concreteCCons.key 1 (args.getD 0 .erased) + 1
  else if f = 16 then
    IxCC.Fir.valMeasure concretePrimBytesFirProg.known concreteCCons.key 1 (args.getD 0 .erased) + 1
  else if f = 17 then
    valCommonPrefixMeasure concreteCCons.key (args.getD 0 .erased) (args.getD 1 .erased) + 1
  else if f = 18 then
    valUtf8DecodeSteps concreteCCons.key (args.getD 0 .erased) + 1
  else 1

/-- **Complete 19-Function `FirCallBudget` Witness for `concretePrimBytesFirProg`:**
discharges ALL 19 `ixvm.prim.*` + `ixvm.bytes.*` functions unconditionally (combining
kernel-checked `checkDepthTable` for `0..14`, kernel-checked `checkStructRecFun` for `15..16`,
and exact prefix / UTF-8 semantic compression for `17..18`). -/
theorem concretePrim19Program_callBudget :
    IxCC.Fir.FirCallBudget concretePrimBytesFirProg concretePrim19Budget where
  pos {_ _ _ _} _ := by
    unfold concretePrim19Budget
    split
    · omega
    · split
      · omega
      · split
        · omega
        · split
          · omega
          · split <;> omega
  step b _ {f args kAny w} hEq h := by
    match f with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 =>
      have hb : 1 = b := by simpa [concretePrim19Budget] using hEq
      subst hb
      exact concretePrim19Program_compress_o1 (by decide) h
    | 15 =>
      have hb : IxCC.Fir.valMeasure concretePrimBytesFirProg.known concreteCCons.key 1
          (args.getD 0 .erased) + 1 = b := by
        simpa [concretePrim19Budget] using hEq
      subst hb
      exact concretePrim19Program_compress_strByteSize h
    | 16 =>
      have hb : IxCC.Fir.valMeasure concretePrimBytesFirProg.known concreteCCons.key 1
          (args.getD 0 .erased) + 1 = b := by
        simpa [concretePrim19Budget] using hEq
      subst hb
      exact concretePrim19Program_compress_strAppend h
    | 17 =>
      have hb : valCommonPrefixMeasure concreteCCons.key (args.getD 0 .erased) (args.getD 1 .erased) + 1 = b := by
        simpa [concretePrim19Budget] using hEq
      subst hb
      exact concretePrim19Program_compress_strEq h
    | 18 =>
      have hb : valUtf8DecodeSteps concreteCCons.key (args.getD 0 .erased) + 1 = b := by
        simpa [concretePrim19Budget] using hEq
      subst hb
      exact concretePrim19Program_compress_strLastChar h
    | n + 19 =>
      have hnone := concretePrim19Program_fun?_none_of_ge (Nat.le_add_left 19 n)
      unfold IxCC.Fir.evalCall at h
      rw [hnone] at h
      cases h

/-- **End-to-End `Recheck.runFir` + `Src.run` Lifting for `concretePrimBytesFirProg`
(ZERO `hLamClk` / `hAnfClk`):** any certified front run producing `f.fir = concretePrimBytesFirProg`
lifts directly from `Src.run` into `Fir.run` at exact `concretePrim19Budget` via
`ClockedFrontBounds.front_fir_forward_of_budget_eq`! -/
theorem concretePrim19Program_frontFir_forward_eq
    {cfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {f : IxCC.Recheck.FrontFir} (hf : IxCC.Recheck.runFir cfg Psrc c = .ok f)
    (hFirEq : f.fir = concretePrimBytesFirProg)
    {idx : Nat} {addr : IxCC.Ixon.Address} {root : IxCC.Src.CId} {g : FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root))
    (hexp : f.fir.exports[idx]? = some g)
    {srcArgs : List IxCC.Src.Value} {firArgs : List Val}
    (hargs : IxCC.Recheck.StructuredArgs f srcArgs firArgs)
    (hexact : IxCC.Recheck.ExactDeclaredFO f.src idx firArgs.length)
    {kSrc : Nat} {vSrc : IxCC.Src.Value} (hSrcRun : IxCC.Src.run f.src kSrc root srcArgs = .ok vSrc)
    {firOut : Val} {o : IxCC.Sem.Obs}
    (hv : ∃ vAnf0, IxCC.Fir.Proof.VR f.anf vAnf0 firOut)
    (hoSrc : f.srcObs vSrc = some o) (hoOut : IxCC.Fir.obsV firOut = some o)
    {bindSlope bindSlack d' : Nat}
    (hBound : concretePrim19Budget g firArgs ≤ IxCC.Recheck.linearClock bindSlope bindSlack d') :
    ∃ kFir,
      kFir ≤ IxCC.Recheck.linearClock bindSlope bindSlack d' ∧
      IxCC.Fir.run f.fir kFir g firArgs = .ok firOut :=
  IxCC.Recheck.front_fir_forward_of_budget_eq hf hsrc hexp hargs hexact
    (hFirEq ▸ concretePrim19Program_callBudget) hSrcRun hv hoSrc hoOut hBound

end ClockedFrontBoundsPrim19

/-! ### Subsection 6.2: Concrete `Blake3Linear` Fir Call-Graph Witness (`checkDepthTable` + `checkStructRecFun` + Multi-Level `FirCallBudget`) -/

section ClockedFrontBoundsBlake3Linear

/-- Helper code builder: peels up to `n` cons cells (`concreteCCons`, field `1`) from `vCur`,
stopping early at `concreteCNil` (0 calls, depth 1). -/
def firCodePeelByteList : Nat → IxCC.Fir.Var → IxCC.Fir.Var → Code
  | 0, vCur, _ => .ret (.var vCur)
  | n + 1, vCur, vNext =>
    .case vCur
      [ .mk concreteCNil.key (.ret (.var vCur))
      , .mk concreteCCons.key
          (.bind vNext (.proj vCur concreteCCons.key 1)
            (firCodePeelByteList n vNext (vNext + 1))) ]
      none

/-- Helper code builder: prepends `n` byte cons cells onto `tailVar` (0 calls, depth 1). -/
def firCodePrependZeros : Nat → IxCC.Fir.Var → IxCC.Fir.Var → Code
  | 0, _, tailVar => .ret (.var tailVar)
  | n + 1, vBase, tailVar =>
    .bind vBase (.ctor concreteCCons [.lit (.nat 0), .var tailVar])
      (firCodePrependZeros n (vBase + 1) vBase)

/-- Closed concrete `IxCC.Fir.Program` faithfully modeling the exact `Blake3Linear` call-graph
and structural-recursion hierarchy (`FunId` `0..20`):
- `0..11`: 12 DAG helpers (`mix4`, `initState`, `permuteBlock`, `parentBlock`, `takeWord4`,
  `takeQuad16`, `takeBlock64`, `roundNat`, `compressNat`, `parentCV`, `parentRootCV`,
  `prependDigestWords`), certified at exact depths `1..4` by `checkDepthTable` (`by decide`).
- `12..13`: `mergeLoop` and `finalizeStack`, certified as structurally recursive on their CV stack
  (`H = 4`) by `checkStructRecFun` (`by decide`).
- `14..16`: `finishFinalBlock`, `hashByteLoop`, `hashBlockFast` (multi-level nested recursion).
- `17..20`: all 4 `Blake3Linear` certified-binding entrypoints:
  `blake3.hash_words` (`17`), `blake3.hash` (`18`), `blake3.hash_leaf33` (`19`),
  `blake3.hash_node65` (`20`). -/
def concreteBlake3LinearFirProg : Program :=
  let zero8 : List Arg := List.replicate 8 (.lit (.nat 0))
  let m : IxCC.Src.NatMap Fun :=
    ((((((((((((((((((((IxCC.Src.NatMap.leaf
      -- 0: mix4 (depth 1)
      |>.insert 0 (mkConcreteFun 0 [(0, .word), (1, .word)]
            (.bind 2 (.prim .natAdd [.var 0, .var 1]) (.ret (.var 2)))))
      -- 1: initState (depth 1)
      |>.insert 1 (mkConcreteFun 1 [(0, .obj)] (.ret (.var 0))))
      -- 2: permuteBlock (depth 1)
      |>.insert 2 (mkConcreteFun 2 [(0, .obj)] (.ret (.var 0))))
      -- 3: parentBlock (depth 1)
      |>.insert 3 (mkConcreteFun 3 [(0, .obj), (1, .obj)] (.ret (.var 0))))
      -- 4: takeWord4 (depth 1, peels 4 cons cells)
      |>.insert 4 (mkConcreteFun 4 [(0, .obj)] (firCodePeelByteList 4 0 1)))
      -- 5: takeQuad16 (depth 2, 4 × takeWord4 = 16 bytes)
      |>.insert 5 (mkConcreteFun 5 [(0, .obj)]
            (.bind 1 (.call 4 [.var 0])
              (.bind 2 (.call 4 [.var 1])
                (.bind 3 (.call 4 [.var 2])
                  (.tcall 4 [.var 3]))))))
      -- 6: takeBlock64 (depth 3, 4 × takeQuad16 = 64 bytes)
      |>.insert 6 (mkConcreteFun 6 [(0, .obj)]
            (.bind 1 (.call 5 [.var 0])
              (.bind 2 (.call 5 [.var 1])
                (.bind 3 (.call 5 [.var 2])
                  (.tcall 5 [.var 3]))))))
      -- 7: roundNat (depth 2, calls mix4)
      |>.insert 7 (mkConcreteFun 7 [(0, .obj)]
            (.bind 1 (.call 0 [.lit (.nat 0), .lit (.nat 1)]) (.ret (.var 0)))))
      -- 8: compressNat (depth 3, calls initState, roundNat, permuteBlock)
      |>.insert 8 (mkConcreteFun 8 [(0, .obj)]
            (.bind 1 (.call 1 [.var 0])
              (.bind 2 (.call 7 [.var 1])
                (.tcall 2 [.var 2])))))
      -- 9: parentCV (depth 4, calls parentBlock, compressNat)
      |>.insert 9 (mkConcreteFun 9 [(0, .obj), (1, .obj)]
            (.bind 2 (.call 3 [.var 0, .var 1]) (.tcall 8 [.var 2]))))
      -- 10: parentRootCV (depth 4, calls parentBlock, compressNat)
      |>.insert 10 (mkConcreteFun 10 [(0, .obj), (1, .obj)]
            (.bind 2 (.call 3 [.var 0, .var 1]) (.tcall 8 [.var 2]))))
      -- 11: prependDigestWords (depth 1, prepends 32 bytes onto tail)
      |>.insert 11 (mkConcreteFun 11 [(0, .obj), (1, .obj)] (firCodePrependZeros 32 2 1)))
      -- 12: mergeLoop (t, cv, stack) — structurally recursive on stack (param 2, H = 4)
      |>.insert 12 (mkConcreteFun 12 [(0, .word), (1, .obj), (2, .obj)]
            (.case 2
              [ .mk concreteCNil.key
                  (.bind 3 (.ctor concreteCCons [.var 1, .var 2]) (.ret (.var 3)))
              , .mk concreteCCons.key
                  (.bind 3 (.prim .natMod [.var 0, .lit (.nat 2)])
                    (.bind 4 (.prim .natBeq [.var 3, .lit (.nat 0)])
                      (.case 4
                        [ .mk concreteCTrue.key
                            (.bind 5 (.proj 2 concreteCCons.key 0)
                              (.bind 6 (.proj 2 concreteCCons.key 1)
                                (.bind 7 (.prim .natDiv [.var 0, .lit (.nat 2)])
                                  (.bind 8 (.call 9 [.var 5, .var 1])
                                    (.tcall 12 [.var 7, .var 8, .var 6])))))
                        , .mk concreteCFalse.key
                            (.bind 5 (.ctor concreteCCons [.var 1, .var 2]) (.ret (.var 5))) ]
                        none))) ]
              none)))
      -- 13: finalizeStack (rightCV, left, rest) — structurally recursive on rest (param 2, H = 4)
      |>.insert 13 (mkConcreteFun 13 [(0, .obj), (1, .obj), (2, .obj)]
            (.case 2
              [ .mk concreteCNil.key (.tcall 10 [.var 1, .var 0])
              , .mk concreteCCons.key
                  (.bind 3 (.proj 2 concreteCCons.key 0)
                    (.bind 4 (.proj 2 concreteCCons.key 1)
                      (.bind 5 (.call 9 [.var 1, .var 0])
                        (.tcall 13 [.var 5, .var 3, .var 4])))) ]
              none)))
      -- 14: finishFinalBlock (cv, stack)
      |>.insert 14 (mkConcreteFun 14 [(0, .obj), (1, .obj)]
            (.case 1
              [ .mk concreteCNil.key (.tcall 8 [.var 0])
              , .mk concreteCCons.key
                  (.bind 2 (.proj 1 concreteCCons.key 0)
                    (.bind 3 (.proj 1 concreteCCons.key 1)
                      (.bind 4 (.call 8 [.var 0])
                        (.tcall 13 [.var 4, .var 2, .var 3])))) ]
              none)))
      -- 15: hashByteLoop (bs, chunkCounter, cv, stack)
      |>.insert 15 (mkConcreteFun 15 [(0, .obj), (1, .word), (2, .obj), (3, .obj)]
            (.case 0
              [ .mk concreteCNil.key (.tcall 14 [.var 2, .var 3])
              , .mk concreteCCons.key
                  (.bind 4 (.proj 0 concreteCCons.key 1)
                    (.bind 5 (.call 8 [.var 2])
                      (.bind 6 (.prim .natAdd [.var 1, .lit (.nat 1)])
                        (.bind 7 (.call 12 [.var 6, .var 5, .var 3])
                          (.tcall 15 [.var 4, .var 6, .var 5, .var 7]))))) ]
              none)))
      -- 16: hashBlockFast (fuel, bs, chunkCounter, cv, stack)
      |>.insert 16 (mkConcreteFun 16 [(0, .word), (1, .obj), (2, .word), (3, .obj), (4, .obj)]
            (.bind 5 (.prim .natBeq [.var 0, .lit (.nat 0)])
              (.case 5
                [ .mk concreteCTrue.key (.tcall 15 [.var 1, .var 2, .var 3, .var 4])
                , .mk concreteCFalse.key
                    (.bind 6 (.call 6 [.var 1])
                      (.case 6
                        [ .mk concreteCNil.key (.tcall 14 [.var 3, .var 4])
                        , .mk concreteCCons.key
                            (.bind 11 (.proj 6 concreteCCons.key 1)
                              (.bind 7 (.call 8 [.var 3])
                                (.bind 8 (.prim .natAdd [.var 2, .lit (.nat 1)])
                                  (.bind 9 (.call 12 [.var 8, .var 7, .var 4])
                                    (.bind 10 (.prim .natSub [.var 0, .lit (.nat 1)])
                                      (.tcall 16 [.var 10, .var 6, .var 8, .var 7, .var 9])))))) ]
                        none)) ]
                none))))
      -- 17: blake3.hash_words (bs)
      |>.insert 17 (mkConcreteFun 17 [(0, .obj)]
            (.bind 1 (.ctor concreteCDigestWords zero8)
              (.bind 2 (.ctor concreteCNil [])
                (.tcall 16 [.lit (.nat natLimit), .var 0, .lit (.nat 0), .var 1, .var 2])))))
      -- 18: blake3.hash (bs)
      |>.insert 18 (mkConcreteFun 18 [(0, .obj)]
            (.bind 1 (.call 17 [.var 0])
              (.bind 2 (.ctor concreteCNil [])
                (.tcall 11 [.var 1, .var 2])))))
      -- 19: blake3.hash_leaf33 (d)
      |>.insert 19 (mkConcreteFun 19 [(0, .obj)]
            (.bind 1 (.ctor concreteCNil [])
              (.bind 2 (.call 11 [.var 0, .var 1])
                (.bind 3 (.ctor concreteCCons [.lit (.nat 0), .var 2])
                  (.tcall 17 [.var 3]))))))
      -- 20: blake3.hash_node65 (dL, dR)
      |>.insert 20 (mkConcreteFun 20 [(0, .obj), (1, .obj)]
            (.bind 2 (.ctor concreteCNil [])
              (.bind 3 (.call 11 [.var 1, .var 2])
                (.bind 4 (.call 11 [.var 0, .var 3])
                  (.bind 5 (.ctor concreteCCons [.lit (.nat 1), .var 4])
                    (.tcall 17 [.var 5]))))))
  { funs := m
  , size := 21
  , exports := List.range 21
  , ctors := concreteLamCtors
  , known := concreteKnown }

/-- Static DAG call-depth table for all 12 non-recursive `Blake3Linear` helpers (`FunId` `0..11`). -/
def concreteBlake3DagTable : List (FunId × Nat) :=
  [(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (6, 3), (7, 2), (8, 3), (9, 4), (10, 4), (11, 1)]

/-- **Decidable `checkDepthTable` certificate (12/12 `Blake3Linear` DAG helpers):**
kernel-verified by `decide`! -/
theorem concreteBlake3LinearFirProg_checkDepthTable_dag :
    IxCC.Fir.checkDepthTable concreteBlake3LinearFirProg concreteBlake3DagTable = true := by
  decide

/-- **Decidable `checkStructRecFun` certificate for `Blake3Linear.mergeLoop` (`FunId 12`):**
structurally recursive on CV stack (param `2`, `concreteCCons`, field `1`, helper `parentCV` depth `4`). -/
theorem concreteBlake3LinearFirProg_checkStructRec_mergeLoop :
    IxCC.Fir.checkStructRecFun concreteBlake3LinearFirProg concreteBlake3DagTable
      12 2 concreteCCons.key 1 4 = true := by
  decide

/-- **Decidable `checkStructRecFun` certificate for `Blake3Linear.finalizeStack` (`FunId 13`):**
structurally recursive on CV stack tail (param `2`, `concreteCCons`, field `1`, helpers depth `4`). -/
theorem concreteBlake3LinearFirProg_checkStructRec_finalizeStack :
    IxCC.Fir.checkStructRecFun concreteBlake3LinearFirProg concreteBlake3DagTable
      13 2 concreteCCons.key 1 4 = true := by
  decide

theorem concreteBlake3LinearFirProg_boolPins :
    FirBoolPins concreteBlake3LinearFirProg concreteCFalse concreteCTrue where
  falseKey := rfl
  trueKey := rfl
  falseInfo := by rfl
  trueInfo := by rfl
  falseArity := rfl
  trueArity := rfl
  keyNe := by decide

private def b3ListLen (v : Val) : Nat :=
  IxCC.Fir.valMeasure concreteBlake3LinearFirProg.known concreteCCons.key 1 v

private def b3NatVal : Val → Nat
  | .lit (.nat n) => n
  | _ => 0

/-- Exact multi-level call-depth budget for `hashBlockFast` on `(fuel, n, s)`. -/
def blake3FastBudget (fuel n s : Nat) : Nat :=
  if n ≤ 64 * fuel then 2 * (n / 64) + s + 7
  else fuel + 2 * (n - 64 * fuel) + (s + fuel) + 7

private theorem asCtor_blake3Known (v : Val) :
    v.asCtor concreteBlake3LinearFirProg.known =
      match v with
      | .ctor c fs => some (c.key, fs)
      | _ => none := by
  cases v with
  | ctor c fs => rfl
  | erased => rfl
  | lit l =>
    cases l with
    | str _ => rfl
    | nat n => cases n <;> rfl

private theorem b3_case_nilCons_inv {k : Nat} {ρ : Env} {J : List IxCC.Fir.JEntry}
    {x : IxCC.Fir.Var} {cN cC : Code} {v w : Val}
    (hx : ρ.get? x = some v)
    (hev : IxCC.Fir.eval concreteBlake3LinearFirProg k ρ J
      (.case x [.mk concreteCNil.key cN, .mk concreteCCons.key cC] none) = .ok w) :
    (∃ c fs, v = .ctor c fs ∧ c.key = concreteCNil.key ∧
      IxCC.Fir.eval concreteBlake3LinearFirProg k ρ J cN = .ok w) ∨
    (∃ c fs, v = .ctor c fs ∧ c.key = concreteCCons.key ∧
      IxCC.Fir.eval concreteBlake3LinearFirProg k ρ J cC = .ok w) := by
  rw [IxCC.Fir.eval_case, hx, IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok,
      asCtor_blake3Known] at hev
  cases v with
  | lit _ | erased => cases hev
  | ctor c fs =>
    dsimp only at hev
    rw [IxCC.Fir.evalAlts_cons] at hev
    by_cases hN : concreteCNil.key = c.key
    · simp only [hN, ↓reduceIte] at hev
      exact Or.inl ⟨c, fs, rfl, hN.symm, hev⟩
    · simp only [hN, ↓reduceIte] at hev
      rw [IxCC.Fir.evalAlts_cons] at hev
      by_cases hC : concreteCCons.key = c.key
      · simp only [hC, ↓reduceIte] at hev
        exact Or.inr ⟨c, fs, rfl, hC.symm, hev⟩
      · simp only [hC, ↓reduceIte] at hev
        rw [IxCC.Fir.evalAlts_nil] at hev
        cases hev

private theorem b3_case_nil_key {k : Nat} {ρ : Env} {J : List IxCC.Fir.JEntry}
    {x : IxCC.Fir.Var} {cN cC : Code} {c : CtorInfo} {fs : List Val}
    (hx : ρ.get? x = some (.ctor c fs)) (hkey : c.key = concreteCNil.key) :
    IxCC.Fir.eval concreteBlake3LinearFirProg k ρ J
      (.case x [.mk concreteCNil.key cN, .mk concreteCCons.key cC] none) =
      IxCC.Fir.eval concreteBlake3LinearFirProg k ρ J cN := by
  rw [IxCC.Fir.eval_case, hx, IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok,
      asCtor_blake3Known]
  dsimp only
  rw [IxCC.Fir.evalAlts_cons]
  simp only [hkey, ↓reduceIte]

private theorem b3_case_cons_key {k : Nat} {ρ : Env} {J : List IxCC.Fir.JEntry}
    {x : IxCC.Fir.Var} {cN cC : Code} {c : CtorInfo} {fs : List Val}
    (hx : ρ.get? x = some (.ctor c fs)) (hkey : c.key = concreteCCons.key) :
    IxCC.Fir.eval concreteBlake3LinearFirProg k ρ J
      (.case x [.mk concreteCNil.key cN, .mk concreteCCons.key cC] none) =
      IxCC.Fir.eval concreteBlake3LinearFirProg k ρ J cC := by
  have hne : concreteCNil.key ≠ c.key := by rw [hkey]; decide
  rw [IxCC.Fir.eval_case, hx, IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok,
      asCtor_blake3Known]
  dsimp only
  rw [IxCC.Fir.evalAlts_cons]
  simp only [hne, ↓reduceIte]
  rw [IxCC.Fir.evalAlts_cons]
  simp only [hkey, ↓reduceIte]

private theorem b3_bind_proj_cons_inv {k : Nat} {ρ : Env} {J : List IxCC.Fir.JEntry}
    {x y : IxCC.Fir.Var} {i : Nat} {c' : Code} {c : CtorInfo} {fs : List Val} {w : Val}
    (hy : ρ.get? y = some (.ctor c fs)) (hck : c.key = concreteCCons.key)
    (hev : IxCC.Fir.eval concreteBlake3LinearFirProg k ρ J
      (.bind x (.proj y concreteCCons.key i) c') = .ok w) :
    ∃ v, fs[i]? = some v ∧ IxCC.Fir.eval concreteBlake3LinearFirProg k (ρ.insert x v) J c' = .ok w := by
  rw [IxCC.Fir.eval_bind_proj, IxCC.Fir.evalRhs_proj, hy, IxCC.Sem.Result.ofOption,
      IxCC.Sem.Result.bind_ok, IxCC.Fir.projVal, asCtor_blake3Known] at hev
  dsimp only at hev
  simp only [hck, ↓reduceIte] at hev
  cases hfi : fs[i]? with
  | none => rw [hfi] at hev; cases hev
  | some v =>
    rw [hfi, IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok] at hev
    exact ⟨v, rfl, hev⟩

private theorem b3_bind_natPrim2_inv {k : Nat} {ρ : Env} {J : List IxCC.Fir.JEntry}
    {x : IxCC.Fir.Var} {op : IxCC.Lam.Prim} {a b : Arg} {c' : Code} {va vb w : Val}
    (ha : a.eval ρ = some va) (hb : b.eval ρ = some vb)
    (hop : ∀ p, op ≠ .arr p)
    (hev : IxCC.Fir.eval concreteBlake3LinearFirProg k ρ J (.bind x (.prim op [a, b]) c') = .ok w) :
    ∃ m n : Nat, va = .lit (.nat m) ∧ vb = .lit (.nat n) := by
  rw [IxCC.Fir.eval_bind_prim, IxCC.Fir.evalRhs_prim] at hev
  have hargs : IxCC.Fir.evalArgs ρ [a, b] = some [va, vb] := by
    simp [IxCC.Fir.evalArgs, ha, hb]
  rw [hargs, IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok] at hev
  have hNonNat : IxCC.Fir.natArgs [va, vb] = none → False := fun hnn => by
    unfold IxCC.Fir.primResult at hev
    rw [hnn] at hev
    cases op with
    | arr p => exact hop p rfl
    | _ => simp [IxCC.Fir.arrResult] at hev; cases hev
  cases va with
  | ctor _ _ | erased => exact absurd rfl hNonNat
  | lit l0 =>
    cases l0 with
    | str _ => exact absurd rfl hNonNat
    | nat m =>
      cases vb with
      | ctor _ _ | erased => exact absurd rfl hNonNat
      | lit l1 =>
        cases l1 with
        | str _ => exact absurd rfl hNonNat
        | nat n => exact ⟨m, n, rfl, rfl⟩

private theorem b3ListLen_nil {c : CtorInfo} {fs : List Val} (hk : c.key = concreteCNil.key) :
    b3ListLen (.ctor c fs) = 0 := by
  unfold b3ListLen
  rw [IxCC.Fir.valMeasure]
  have hne : c.key ≠ concreteCCons.key := by rw [hk]; decide
  simp [hne]

private theorem b3ListLen_cons_step {c : CtorInfo} {fs : List Val} {tl : Val}
    (hk : c.key = concreteCCons.key) (htl : fs[1]? = some tl) :
    b3ListLen (.ctor c fs) = 1 + b3ListLen tl := by
  unfold b3ListLen
  conv => lhs; rw [IxCC.Fir.valMeasure]
  simp only [hk, ↓reduceIte]
  split
  · next tl' heq => rw [htl] at heq; cases heq; rfl
  · next heq => rw [htl] at heq; cases heq

private theorem b3ListLen_ctor_cons (hd tl : Val) :
    b3ListLen (.ctor concreteCCons [hd, tl]) = 1 + b3ListLen tl :=
  b3ListLen_cons_step rfl rfl

private theorem b3_peelByteList_len :
    ∀ (n : Nat) {k : Nat} {ρ : Env} {J : List IxCC.Fir.JEntry}
      {vCur vNext : IxCC.Fir.Var} {cur w : Val},
      ρ.get? vCur = some cur →
      IxCC.Fir.eval concreteBlake3LinearFirProg k ρ J (firCodePeelByteList n vCur vNext) = .ok w →
      b3ListLen w = b3ListLen cur - n
  | 0, _, _, _, _, _, _, _, hcur, hev => by
    rw [firCodePeelByteList, IxCC.Fir.eval_ret, Arg.eval, hcur, IxCC.Sem.Result.ofOption] at hev
    cases hev
    omega
  | n + 1, k, ρ, J, vCur, vNext, cur, w, hcur, hev => by
    rw [firCodePeelByteList] at hev
    rcases b3_case_nilCons_inv (v := cur) hcur hev with
      ⟨c, fs, rfl, hk, hN⟩ | ⟨c, fs, rfl, hk, hC⟩
    · rw [IxCC.Fir.eval_ret, Arg.eval, hcur, IxCC.Sem.Result.ofOption] at hN
      cases hN
      rw [b3ListLen_nil hk]; omega
    · obtain ⟨tl, htl, h1⟩ := b3_bind_proj_cons_inv hcur hk hC
      have ih := b3_peelByteList_len n (vCur := vNext) (vNext := vNext + 1) (cur := tl)
        (by simp [IxCC.Src.NatMap.get?_insert_self]) h1
      rw [b3ListLen_cons_step hk htl]
      omega

private theorem b3_takeWord4_len {k : Nat} {bs w : Val}
    (h : IxCC.Fir.run concreteBlake3LinearFirProg k 4 [bs] = .ok w) :
    b3ListLen w = b3ListLen bs - 4 := by
  have hfun : concreteBlake3LinearFirProg.fun? 4 =
      some (mkConcreteFun 4 [(0, .obj)] (firCodePeelByteList 4 0 1)) := by rfl
  cases k with
  | zero =>
    rw [IxCC.Fir.run_eq, IxCC.Fir.evalCall_of _ _ hfun] at h
    simp [IxCC.Fir.callFun, mkConcreteFun] at h
  | succ k' =>
    rw [firRun_unfold hfun rfl] at h
    dsimp only [mkConcreteFun, List.map, IxCC.Fir.bindAll] at h
    exact b3_peelByteList_len 4 (by simp [IxCC.Src.NatMap.get?_insert_self]) h

private theorem b3_takeQuad16_len {k : Nat} {bs w : Val}
    (h : IxCC.Fir.run concreteBlake3LinearFirProg k 5 [bs] = .ok w) :
    b3ListLen w = b3ListLen bs - 16 := by
  have hfun : concreteBlake3LinearFirProg.fun? 5 =
      some (mkConcreteFun 5 [(0, .obj)]
        (.bind 1 (.call 4 [.var 0])
          (.bind 2 (.call 4 [.var 1])
            (.bind 3 (.call 4 [.var 2])
              (.tcall 4 [.var 3]))))) := by rfl
  cases k with
  | zero =>
    rw [IxCC.Fir.run_eq, IxCC.Fir.evalCall_of _ _ hfun] at h
    simp [IxCC.Fir.callFun, mkConcreteFun] at h
  | succ k' =>
    rw [firRun_unfold hfun rfl] at h
    dsimp only [mkConcreteFun, List.map, IxCC.Fir.bindAll] at h
    rw [IxCC.Fir.eval_bindCall] at h
    simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert, IxCC.Sem.Result.ofOption,
      IxCC.Sem.Result.bind_ok] at h
    cases hc1 : IxCC.Fir.evalCall concreteBlake3LinearFirProg k' 4 [bs] with
    | timeout | resource _ | trap | stuck => rw [hc1] at h; cases h
    | ok v1 =>
      rw [hc1, IxCC.Sem.Result.bind_ok, IxCC.Fir.eval_bindCall] at h
      simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert, IxCC.Sem.Result.ofOption,
        IxCC.Sem.Result.bind_ok] at h
      cases hc2 : IxCC.Fir.evalCall concreteBlake3LinearFirProg k' 4 [v1] with
      | timeout | resource _ | trap | stuck => rw [hc2] at h; cases h
      | ok v2 =>
        rw [hc2, IxCC.Sem.Result.bind_ok, IxCC.Fir.eval_bindCall] at h
        simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert, IxCC.Sem.Result.ofOption,
          IxCC.Sem.Result.bind_ok] at h
        cases hc3 : IxCC.Fir.evalCall concreteBlake3LinearFirProg k' 4 [v2] with
        | timeout | resource _ | trap | stuck => rw [hc3] at h; cases h
        | ok v3 =>
          rw [hc3, IxCC.Sem.Result.bind_ok, IxCC.Fir.eval_tcall] at h
          simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert, IxCC.Sem.Result.ofOption,
            IxCC.Sem.Result.bind_ok] at h
          have h1 := b3_takeWord4_len hc1
          have h2 := b3_takeWord4_len hc2
          have h3 := b3_takeWord4_len hc3
          have h4 := b3_takeWord4_len h
          omega

private theorem b3_takeBlock64_len {k : Nat} {bs w : Val}
    (h : IxCC.Fir.run concreteBlake3LinearFirProg k 6 [bs] = .ok w) :
    b3ListLen w = b3ListLen bs - 64 := by
  have hfun : concreteBlake3LinearFirProg.fun? 6 =
      some (mkConcreteFun 6 [(0, .obj)]
        (.bind 1 (.call 5 [.var 0])
          (.bind 2 (.call 5 [.var 1])
            (.bind 3 (.call 5 [.var 2])
              (.tcall 5 [.var 3]))))) := by rfl
  cases k with
  | zero =>
    rw [IxCC.Fir.run_eq, IxCC.Fir.evalCall_of _ _ hfun] at h
    simp [IxCC.Fir.callFun, mkConcreteFun] at h
  | succ k' =>
    rw [firRun_unfold hfun rfl] at h
    dsimp only [mkConcreteFun, List.map, IxCC.Fir.bindAll] at h
    rw [IxCC.Fir.eval_bindCall] at h
    simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert, IxCC.Sem.Result.ofOption,
      IxCC.Sem.Result.bind_ok] at h
    cases hc1 : IxCC.Fir.evalCall concreteBlake3LinearFirProg k' 5 [bs] with
    | timeout | resource _ | trap | stuck => rw [hc1] at h; cases h
    | ok v1 =>
      rw [hc1, IxCC.Sem.Result.bind_ok, IxCC.Fir.eval_bindCall] at h
      simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert, IxCC.Sem.Result.ofOption,
        IxCC.Sem.Result.bind_ok] at h
      cases hc2 : IxCC.Fir.evalCall concreteBlake3LinearFirProg k' 5 [v1] with
      | timeout | resource _ | trap | stuck => rw [hc2] at h; cases h
      | ok v2 =>
        rw [hc2, IxCC.Sem.Result.bind_ok, IxCC.Fir.eval_bindCall] at h
        simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert, IxCC.Sem.Result.ofOption,
          IxCC.Sem.Result.bind_ok] at h
        cases hc3 : IxCC.Fir.evalCall concreteBlake3LinearFirProg k' 5 [v2] with
        | timeout | resource _ | trap | stuck => rw [hc3] at h; cases h
        | ok v3 =>
          rw [hc3, IxCC.Sem.Result.bind_ok, IxCC.Fir.eval_tcall] at h
          simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert, IxCC.Sem.Result.ofOption,
            IxCC.Sem.Result.bind_ok] at h
          have h1 := b3_takeQuad16_len hc1
          have h2 := b3_takeQuad16_len hc2
          have h3 := b3_takeQuad16_len hc3
          have h4 := b3_takeQuad16_len h
          omega

private theorem b3_prependZeros_len :
    ∀ (n : Nat) {k : Nat} {ρ : Env} {J : List IxCC.Fir.JEntry}
      {vBase tailVar : IxCC.Fir.Var} {tl w : Val},
      ρ.get? tailVar = some tl →
      IxCC.Fir.eval concreteBlake3LinearFirProg k ρ J (firCodePrependZeros n vBase tailVar) = .ok w →
      b3ListLen w = b3ListLen tl + n
  | 0, _, _, _, _, _, _, _, htl, hev => by
    rw [firCodePrependZeros, IxCC.Fir.eval_ret, Arg.eval, htl, IxCC.Sem.Result.ofOption] at hev
    cases hev
    omega
  | n + 1, k, ρ, J, vBase, tailVar, tl, w, htl, hev => by
    rw [firCodePrependZeros] at hev
    rw [firEval_bind_ctor (vs := [.lit (.nat 0), tl])
          (by simp [IxCC.Fir.evalArgs, Arg.eval, htl]) rfl] at hev
    have ih := b3_prependZeros_len n (vBase := vBase + 1) (tailVar := vBase)
      (tl := .ctor concreteCCons [.lit (.nat 0), tl])
      (by simp [IxCC.Src.NatMap.get?_insert_self]) hev
    rw [b3ListLen_ctor_cons] at ih
    omega

private theorem b3_prependDigestWords_len {k : Nat} {d tl w : Val}
    (h : IxCC.Fir.run concreteBlake3LinearFirProg k 11 [d, tl] = .ok w) :
    b3ListLen w = b3ListLen tl + 32 := by
  have hfun : concreteBlake3LinearFirProg.fun? 11 =
      some (mkConcreteFun 11 [(0, .obj), (1, .obj)] (firCodePrependZeros 32 2 1)) := by rfl
  cases k with
  | zero =>
    rw [IxCC.Fir.run_eq, IxCC.Fir.evalCall_of _ _ hfun] at h
    simp [IxCC.Fir.callFun, mkConcreteFun] at h
  | succ k' =>
    rw [firRun_unfold hfun rfl] at h
    dsimp only [mkConcreteFun, List.map, IxCC.Fir.bindAll] at h
    exact b3_prependZeros_len 32 (by simp [IxCC.Src.NatMap.get?_insert]) h

private theorem b3_mergeLoop_len_le :
    ∀ (k : Nat) (vt cv stack w : Val),
      IxCC.Fir.run concreteBlake3LinearFirProg k 12 [vt, cv, stack] = .ok w →
      b3ListLen w ≤ b3ListLen stack + 1
  | 0, _, _, _, _, h => by
    have hfun : concreteBlake3LinearFirProg.fun? 12 =
        some (mkConcreteFun 12 [(0, .word), (1, .obj), (2, .obj)]
          (.case 2
            [ .mk concreteCNil.key
                (.bind 3 (.ctor concreteCCons [.var 1, .var 2]) (.ret (.var 3)))
            , .mk concreteCCons.key
                (.bind 3 (.prim .natMod [.var 0, .lit (.nat 2)])
                  (.bind 4 (.prim .natBeq [.var 3, .lit (.nat 0)])
                    (.case 4
                      [ .mk concreteCTrue.key
                          (.bind 5 (.proj 2 concreteCCons.key 0)
                            (.bind 6 (.proj 2 concreteCCons.key 1)
                              (.bind 7 (.prim .natDiv [.var 0, .lit (.nat 2)])
                                (.bind 8 (.call 9 [.var 5, .var 1])
                                  (.tcall 12 [.var 7, .var 8, .var 6])))))
                      , .mk concreteCFalse.key
                          (.bind 5 (.ctor concreteCCons [.var 1, .var 2]) (.ret (.var 5))) ]
                      none))) ]
            none)) := by rfl
    rw [IxCC.Fir.run_eq, IxCC.Fir.evalCall_of _ _ hfun] at h
    simp [IxCC.Fir.callFun, mkConcreteFun] at h
  | k' + 1, vt, cv, stack, w, h => by
    have hfun : concreteBlake3LinearFirProg.fun? 12 =
        some (mkConcreteFun 12 [(0, .word), (1, .obj), (2, .obj)]
          (.case 2
            [ .mk concreteCNil.key
                (.bind 3 (.ctor concreteCCons [.var 1, .var 2]) (.ret (.var 3)))
            , .mk concreteCCons.key
                (.bind 3 (.prim .natMod [.var 0, .lit (.nat 2)])
                  (.bind 4 (.prim .natBeq [.var 3, .lit (.nat 0)])
                    (.case 4
                      [ .mk concreteCTrue.key
                          (.bind 5 (.proj 2 concreteCCons.key 0)
                            (.bind 6 (.proj 2 concreteCCons.key 1)
                              (.bind 7 (.prim .natDiv [.var 0, .lit (.nat 2)])
                                (.bind 8 (.call 9 [.var 5, .var 1])
                                  (.tcall 12 [.var 7, .var 8, .var 6])))))
                      , .mk concreteCFalse.key
                          (.bind 5 (.ctor concreteCCons [.var 1, .var 2]) (.ret (.var 5))) ]
                      none))) ]
            none)) := by rfl
    have hp := concreteBlake3LinearFirProg_boolPins
    rw [firRun_unfold hfun rfl] at h
    dsimp only [mkConcreteFun, List.map, IxCC.Fir.bindAll] at h
    rcases b3_case_nilCons_inv (v := stack) (by simp [IxCC.Src.NatMap.get?_insert]) h with
      ⟨c, fs, rfl, hk, hN⟩ | ⟨c, fs, rfl, hk, hC⟩
    · rw [firEval_bind_ctor (vs := [cv, .ctor c fs])
            (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl,
          IxCC.Fir.eval_ret] at hN
      simp only [Arg.eval, IxCC.Src.NatMap.get?_insert_self, IxCC.Sem.Result.ofOption,
        IxCC.Sem.Result.ok.injEq] at hN
      subst hN
      rw [b3ListLen_ctor_cons, b3ListLen_nil hk]
    · obtain ⟨t, _, rfl, _⟩ := b3_bind_natPrim2_inv (va := vt) (vb := .lit (.nat 2))
        (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl (by intro _ hc; cases hc) hC
      rw [firEval_bind_prim (evalRhs_natMod (m := t) (n := 2)
            (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)] at hC
      rw [firEval_bind_prim (evalRhs_natBeq hp (m := t % 2) (n := 0)
            (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)] at hC
      rw [firEval_case_bool (b := Nat.beq (t % 2) 0) hp
            (by simp [IxCC.Src.NatMap.get?_insert_self])] at hC
      cases hmod : Nat.beq (t % 2) 0 with
      | false =>
        simp only [hmod, Bool.false_eq_true, ↓reduceIte] at hC
        rw [firEval_bind_ctor (vs := [cv, .ctor c fs])
              (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl,
            IxCC.Fir.eval_ret] at hC
        simp only [Arg.eval, IxCC.Src.NatMap.get?_insert_self, IxCC.Sem.Result.ofOption,
          IxCC.Sem.Result.ok.injEq] at hC
        subst hC
        rw [b3ListLen_ctor_cons]
        omega
      | true =>
        simp only [hmod, ↓reduceIte] at hC
        obtain ⟨hd, _, h1⟩ := b3_bind_proj_cons_inv (by simp [IxCC.Src.NatMap.get?_insert]; rfl) hk hC
        obtain ⟨tl, htl, h2⟩ := b3_bind_proj_cons_inv (by simp [IxCC.Src.NatMap.get?_insert]; rfl) hk h1
        rw [firEval_bind_prim (evalRhs_natDiv (m := t) (n := 2)
              (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)] at h2
        rw [IxCC.Fir.eval_bindCall] at h2
        simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert,
          IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok] at h2
        cases hc9 : IxCC.Fir.evalCall concreteBlake3LinearFirProg k' 9 [hd, cv] with
        | timeout | resource _ | trap | stuck => rw [hc9] at h2; cases h2
        | ok merged =>
          rw [hc9, IxCC.Sem.Result.bind_ok, IxCC.Fir.eval_tcall] at h2
          simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert,
            IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok] at h2
          have ih := b3_mergeLoop_len_le k' (.lit (.nat (t / 2))) merged tl w h2
          rw [b3ListLen_cons_step hk htl]
          omega

private theorem b3_compress_dag {g d : Nat}
    (hl : IxCC.Fir.lookupDepth concreteBlake3DagTable g = some d)
    {kAny : Nat} {args : List Val} {w : Val}
    (h : IxCC.Fir.run concreteBlake3LinearFirProg kAny g args = .ok w) :
    IxCC.Fir.run concreteBlake3LinearFirProg d g args = .ok w :=
  IxCC.Fir.fir_run_of_checkDepthTable concreteBlake3LinearFirProg_checkDepthTable_dag hl h

private theorem b3_compress_mergeLoop {kAny : Nat} {args : List Val} {w : Val}
    (h : IxCC.Fir.run concreteBlake3LinearFirProg kAny 12 args = .ok w) :
    IxCC.Fir.run concreteBlake3LinearFirProg (b3ListLen (args.getD 2 .erased) + 5) 12 args = .ok w :=
  IxCC.Fir.fir_run_of_checkStructRecFun concreteBlake3LinearFirProg_checkDepthTable_dag
    concreteBlake3LinearFirProg_checkStructRec_mergeLoop h

private theorem b3_compress_finalizeStack {kAny : Nat} {args : List Val} {w : Val}
    (h : IxCC.Fir.run concreteBlake3LinearFirProg kAny 13 args = .ok w) :
    IxCC.Fir.run concreteBlake3LinearFirProg (b3ListLen (args.getD 2 .erased) + 5) 13 args = .ok w :=
  IxCC.Fir.fir_run_of_checkStructRecFun concreteBlake3LinearFirProg_checkDepthTable_dag
    concreteBlake3LinearFirProg_checkStructRec_finalizeStack h

private theorem b3_compress_finishFinalBlock {kAny : Nat} {args : List Val} {w : Val}
    (h : IxCC.Fir.run concreteBlake3LinearFirProg kAny 14 args = .ok w) :
    IxCC.Fir.run concreteBlake3LinearFirProg (b3ListLen (args.getD 1 .erased) + 5) 14 args = .ok w := by
  have hfun : concreteBlake3LinearFirProg.fun? 14 =
      some (mkConcreteFun 14 [(0, .obj), (1, .obj)]
        (.case 1
          [ .mk concreteCNil.key (.tcall 8 [.var 0])
          , .mk concreteCCons.key
              (.bind 2 (.proj 1 concreteCCons.key 0)
                (.bind 3 (.proj 1 concreteCCons.key 1)
                  (.bind 4 (.call 8 [.var 0])
                    (.tcall 13 [.var 4, .var 2, .var 3])))) ]
          none)) := by rfl
  cases args with
  | nil =>
    rw [IxCC.Fir.run_eq, IxCC.Fir.evalCall_of _ _ hfun] at h
    simp [IxCC.Fir.callFun, mkConcreteFun] at h
  | cons cv rest =>
    cases rest with
    | nil =>
      rw [IxCC.Fir.run_eq, IxCC.Fir.evalCall_of _ _ hfun] at h
      simp [IxCC.Fir.callFun, mkConcreteFun] at h
    | cons stack rest2 =>
      cases rest2 with
      | cons _ _ =>
        rw [IxCC.Fir.run_eq, IxCC.Fir.evalCall_of _ _ hfun] at h
        simp [IxCC.Fir.callFun, mkConcreteFun] at h
      | nil =>
        cases kAny with
        | zero =>
          rw [IxCC.Fir.run_eq, IxCC.Fir.evalCall_of _ _ hfun] at h
          simp [IxCC.Fir.callFun, mkConcreteFun] at h
        | succ k' =>
          rw [firRun_unfold hfun rfl] at h ⊢
          dsimp only [mkConcreteFun, List.map, IxCC.Fir.bindAll] at h ⊢
          rcases b3_case_nilCons_inv (v := stack) (by simp [IxCC.Src.NatMap.get?_insert]) h with
            ⟨c, fs, rfl, hk, hN⟩ | ⟨c, fs, rfl, hk, hC⟩
          · rw [b3_case_nil_key (by simp [IxCC.Src.NatMap.get?_insert]; rfl) hk]
            rw [firEval_tcall (vs := [cv]) (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert])] at hN ⊢
            exact (IxCC.Fir.run_mono concreteBlake3LinearFirProg 8 [cv]).ok (by omega)
              (b3_compress_dag (d := 3) rfl hN)
          · rw [b3_case_cons_key (by simp [IxCC.Src.NatMap.get?_insert]; rfl) hk]
            obtain ⟨hd, hfs0, h1⟩ := b3_bind_proj_cons_inv (by simp [IxCC.Src.NatMap.get?_insert]; rfl) hk hC
            rw [firEval_bind_proj (by simp [IxCC.Src.NatMap.get?_insert]) hk hfs0]
            obtain ⟨tl, hfs1, h2⟩ := b3_bind_proj_cons_inv (by simp [IxCC.Src.NatMap.get?_insert]; rfl) hk h1
            rw [firEval_bind_proj (by simp [IxCC.Src.NatMap.get?_insert]) hk hfs1]
            rw [IxCC.Fir.eval_bindCall] at h2 ⊢
            simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert,
              IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok] at h2 ⊢
            cases hc8 : IxCC.Fir.evalCall concreteBlake3LinearFirProg k' 8 [cv] with
            | timeout | resource _ | trap | stuck => rw [hc8] at h2; cases h2
            | ok cOut =>
              rw [hc8, IxCC.Sem.Result.bind_ok] at h2
              have hc8' := (IxCC.Fir.run_mono concreteBlake3LinearFirProg 8 [cv]).ok
                (by omega : 3 ≤ b3ListLen (.ctor c fs) + 4) (b3_compress_dag (d := 3) rfl hc8)
              rw [← IxCC.Fir.run_eq, hc8', IxCC.Sem.Result.bind_ok]
              rw [firEval_tcall (vs := [cOut, hd, tl])
                    (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert])] at h2 ⊢
              have hlen : b3ListLen (.ctor c fs) = 1 + b3ListLen tl := b3ListLen_cons_step hk hfs1
              have h13 := b3_compress_finalizeStack h2
              change IxCC.Fir.run concreteBlake3LinearFirProg (b3ListLen tl + 5) 13 [cOut, hd, tl] = .ok w at h13
              exact (IxCC.Fir.run_mono concreteBlake3LinearFirProg 13 [cOut, hd, tl]).ok (by omega) h13

private theorem b3_compress_hashByteLoop_aux :
    ∀ (kAny : Nat) (bs vcc cv stack w : Val),
      IxCC.Fir.run concreteBlake3LinearFirProg kAny 15 [bs, vcc, cv, stack] = .ok w →
      IxCC.Fir.run concreteBlake3LinearFirProg (2 * b3ListLen bs + b3ListLen stack + 6)
        15 [bs, vcc, cv, stack] = .ok w
  | 0, _, _, _, _, _, h => by
    have hfun : concreteBlake3LinearFirProg.fun? 15 =
        some (mkConcreteFun 15 [(0, .obj), (1, .word), (2, .obj), (3, .obj)]
          (.case 0
            [ .mk concreteCNil.key (.tcall 14 [.var 2, .var 3])
            , .mk concreteCCons.key
                (.bind 4 (.proj 0 concreteCCons.key 1)
                  (.bind 5 (.call 8 [.var 2])
                    (.bind 6 (.prim .natAdd [.var 1, .lit (.nat 1)])
                      (.bind 7 (.call 12 [.var 6, .var 5, .var 3])
                        (.tcall 15 [.var 4, .var 6, .var 5, .var 7]))))) ]
            none)) := by rfl
    rw [IxCC.Fir.run_eq, IxCC.Fir.evalCall_of _ _ hfun] at h
    simp [IxCC.Fir.callFun, mkConcreteFun] at h
  | k' + 1, bs, vcc, cv, stack, w, h => by
    have hfun : concreteBlake3LinearFirProg.fun? 15 =
        some (mkConcreteFun 15 [(0, .obj), (1, .word), (2, .obj), (3, .obj)]
          (.case 0
            [ .mk concreteCNil.key (.tcall 14 [.var 2, .var 3])
            , .mk concreteCCons.key
                (.bind 4 (.proj 0 concreteCCons.key 1)
                  (.bind 5 (.call 8 [.var 2])
                    (.bind 6 (.prim .natAdd [.var 1, .lit (.nat 1)])
                      (.bind 7 (.call 12 [.var 6, .var 5, .var 3])
                        (.tcall 15 [.var 4, .var 6, .var 5, .var 7]))))) ]
            none)) := by rfl
    rw [firRun_unfold hfun rfl] at h ⊢
    dsimp only [mkConcreteFun, List.map, IxCC.Fir.bindAll] at h ⊢
    rcases b3_case_nilCons_inv (v := bs) (by simp [IxCC.Src.NatMap.get?_insert]) h with
      ⟨c, fs, rfl, hk, hN⟩ | ⟨c, fs, rfl, hk, hC⟩
    · rw [b3_case_nil_key (by simp [IxCC.Src.NatMap.get?_insert]; rfl) hk]
      rw [firEval_tcall (vs := [cv, stack])
            (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert])] at hN ⊢
      have h14 := b3_compress_finishFinalBlock hN
      dsimp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some] at h14
      exact (IxCC.Fir.run_mono concreteBlake3LinearFirProg 14 [cv, stack]).ok (by omega) h14
    · rw [b3_case_cons_key (by simp [IxCC.Src.NatMap.get?_insert]; rfl) hk]
      obtain ⟨tl, htl, h1⟩ := b3_bind_proj_cons_inv (by simp [IxCC.Src.NatMap.get?_insert]; rfl) hk hC
      rw [firEval_bind_proj (by simp [IxCC.Src.NatMap.get?_insert]) hk htl]
      rw [IxCC.Fir.eval_bindCall] at h1 ⊢
      simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert,
        IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok] at h1 ⊢
      cases hc8 : IxCC.Fir.evalCall concreteBlake3LinearFirProg k' 8 [cv] with
      | timeout | resource _ | trap | stuck => rw [hc8] at h1; cases h1
      | ok cOut =>
        rw [hc8, IxCC.Sem.Result.bind_ok] at h1
        have hlenBs : b3ListLen (.ctor c fs) = 1 + b3ListLen tl := b3ListLen_cons_step hk htl
        have hc8' := (IxCC.Fir.run_mono concreteBlake3LinearFirProg 8 [cv]).ok
          (by omega : 3 ≤ 2 * b3ListLen (.ctor c fs) + b3ListLen stack + 5)
          (b3_compress_dag (d := 3) rfl hc8)
        rw [← IxCC.Fir.run_eq, hc8', IxCC.Sem.Result.bind_ok]
        obtain ⟨cc, _, rfl, _⟩ := b3_bind_natPrim2_inv (va := vcc) (vb := .lit (.nat 1))
          (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl (by intro _ hc; cases hc) h1
        rw [firEval_bind_prim (evalRhs_natAdd (m := cc) (n := 1)
              (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)] at h1 ⊢
        rw [IxCC.Fir.eval_bindCall] at h1 ⊢
        simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert,
          IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok] at h1 ⊢
        cases hc12 : IxCC.Fir.evalCall concreteBlake3LinearFirProg k' 12 [.lit (.nat (cc + 1)), cOut, stack] with
        | timeout | resource _ | trap | stuck => rw [hc12] at h1; cases h1
        | ok stack' =>
          rw [hc12, IxCC.Sem.Result.bind_ok] at h1
          have h12 := b3_compress_mergeLoop hc12
          change IxCC.Fir.run concreteBlake3LinearFirProg (b3ListLen stack + 5) 12 [.lit (.nat (cc + 1)), cOut, stack] = .ok stack' at h12
          have h12' := (IxCC.Fir.run_mono concreteBlake3LinearFirProg 12 [.lit (.nat (cc + 1)), cOut, stack]).ok
            (by omega : b3ListLen stack + 5 ≤ 2 * b3ListLen (.ctor c fs) + b3ListLen stack + 5) h12
          rw [← IxCC.Fir.run_eq, h12', IxCC.Sem.Result.bind_ok]
          rw [firEval_tcall (vs := [tl, .lit (.nat (cc + 1)), cOut, stack'])
                (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert])] at h1 ⊢
          have hstLe : b3ListLen stack' ≤ b3ListLen stack + 1 := b3_mergeLoop_len_le k' _ _ _ _ hc12
          have ih := b3_compress_hashByteLoop_aux k' tl (.lit (.nat (cc + 1))) cOut stack' w h1
          exact (IxCC.Fir.run_mono concreteBlake3LinearFirProg 15 [tl, .lit (.nat (cc + 1)), cOut, stack']).ok
            (by omega) ih

private theorem b3_compress_hashByteLoop {kAny : Nat} {args : List Val} {w : Val}
    (h : IxCC.Fir.run concreteBlake3LinearFirProg kAny 15 args = .ok w) :
    IxCC.Fir.run concreteBlake3LinearFirProg
      (2 * b3ListLen (args.getD 0 .erased) + b3ListLen (args.getD 3 .erased) + 6)
      15 args = .ok w := by
  have hfun : concreteBlake3LinearFirProg.fun? 15 =
      some (mkConcreteFun 15 [(0, .obj), (1, .word), (2, .obj), (3, .obj)]
        (.case 0
          [ .mk concreteCNil.key (.tcall 14 [.var 2, .var 3])
          , .mk concreteCCons.key
              (.bind 4 (.proj 0 concreteCCons.key 1)
                (.bind 5 (.call 8 [.var 2])
                  (.bind 6 (.prim .natAdd [.var 1, .lit (.nat 1)])
                    (.bind 7 (.call 12 [.var 6, .var 5, .var 3])
                      (.tcall 15 [.var 4, .var 6, .var 5, .var 7]))))) ]
          none)) := by rfl
  match args with
  | [bs, vcc, cv, stack] => exact b3_compress_hashByteLoop_aux kAny bs vcc cv stack w h
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
    rw [IxCC.Fir.run_eq, IxCC.Fir.evalCall_of _ _ hfun] at h
    simp [IxCC.Fir.callFun, mkConcreteFun] at h

private theorem b3_compress_hashBlockFast_aux :
    ∀ (kAny : Nat) (vFuel bs vcc cv stack w : Val),
      IxCC.Fir.run concreteBlake3LinearFirProg kAny 16 [vFuel, bs, vcc, cv, stack] = .ok w →
      IxCC.Fir.run concreteBlake3LinearFirProg
        (blake3FastBudget (b3NatVal vFuel) (b3ListLen bs) (b3ListLen stack))
        16 [vFuel, bs, vcc, cv, stack] = .ok w
  | 0, _, _, _, _, _, _, h => by
    have hfun : concreteBlake3LinearFirProg.fun? 16 =
        some (mkConcreteFun 16 [(0, .word), (1, .obj), (2, .word), (3, .obj), (4, .obj)]
          (.bind 5 (.prim .natBeq [.var 0, .lit (.nat 0)])
            (.case 5
              [ .mk concreteCTrue.key (.tcall 15 [.var 1, .var 2, .var 3, .var 4])
              , .mk concreteCFalse.key
                  (.bind 6 (.call 6 [.var 1])
                    (.case 6
                      [ .mk concreteCNil.key (.tcall 14 [.var 3, .var 4])
                      , .mk concreteCCons.key
                          (.bind 11 (.proj 6 concreteCCons.key 1)
                            (.bind 7 (.call 8 [.var 3])
                              (.bind 8 (.prim .natAdd [.var 2, .lit (.nat 1)])
                                (.bind 9 (.call 12 [.var 8, .var 7, .var 4])
                                  (.bind 10 (.prim .natSub [.var 0, .lit (.nat 1)])
                                    (.tcall 16 [.var 10, .var 6, .var 8, .var 7, .var 9])))))) ]
                      none)) ]
              none))) := by rfl
    rw [IxCC.Fir.run_eq, IxCC.Fir.evalCall_of _ _ hfun] at h
    simp [IxCC.Fir.callFun, mkConcreteFun] at h
  | k' + 1, vFuel, bs, vcc, cv, stack, w, h => by
    have hfun : concreteBlake3LinearFirProg.fun? 16 =
        some (mkConcreteFun 16 [(0, .word), (1, .obj), (2, .word), (3, .obj), (4, .obj)]
          (.bind 5 (.prim .natBeq [.var 0, .lit (.nat 0)])
            (.case 5
              [ .mk concreteCTrue.key (.tcall 15 [.var 1, .var 2, .var 3, .var 4])
              , .mk concreteCFalse.key
                  (.bind 6 (.call 6 [.var 1])
                    (.case 6
                      [ .mk concreteCNil.key (.tcall 14 [.var 3, .var 4])
                      , .mk concreteCCons.key
                          (.bind 11 (.proj 6 concreteCCons.key 1)
                            (.bind 7 (.call 8 [.var 3])
                              (.bind 8 (.prim .natAdd [.var 2, .lit (.nat 1)])
                                (.bind 9 (.call 12 [.var 8, .var 7, .var 4])
                                  (.bind 10 (.prim .natSub [.var 0, .lit (.nat 1)])
                                    (.tcall 16 [.var 10, .var 6, .var 8, .var 7, .var 9])))))) ]
                      none)) ]
              none))) := by rfl
    have hp := concreteBlake3LinearFirProg_boolPins
    have hBpos : 1 ≤ blake3FastBudget (b3NatVal vFuel) (b3ListLen bs) (b3ListLen stack) := by
      unfold blake3FastBudget; split <;> omega
    have hBpred : blake3FastBudget (b3NatVal vFuel) (b3ListLen bs) (b3ListLen stack) =
        (blake3FastBudget (b3NatVal vFuel) (b3ListLen bs) (b3ListLen stack) - 1) + 1 := by omega
    rw [hBpred, firRun_unfold hfun rfl]
    rw [firRun_unfold hfun rfl] at h
    dsimp only [mkConcreteFun, List.map, IxCC.Fir.bindAll] at h ⊢
    obtain ⟨fuel, _, rfl, _⟩ := b3_bind_natPrim2_inv (va := vFuel) (vb := .lit (.nat 0))
      (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl (by intro _ hc; cases hc) h
    rw [firEval_bind_prim (evalRhs_natBeq hp (m := fuel) (n := 0)
          (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)] at h ⊢
    rw [firEval_case_bool (b := Nat.beq fuel 0) hp
          (by simp [IxCC.Src.NatMap.get?_insert_self])] at h ⊢
    change IxCC.Fir.eval concreteBlake3LinearFirProg
      (blake3FastBudget fuel (b3ListLen bs) (b3ListLen stack) - 1) _ _ _ = .ok w
    cases fuel with
    | zero =>
      simp only [Nat.beq_refl, ↓reduceIte] at h ⊢
      rw [firEval_tcall (vs := [bs, vcc, cv, stack])
            (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert])] at h ⊢
      have h15 := b3_compress_hashByteLoop_aux k' bs vcc cv stack w h
      have hle : 2 * b3ListLen bs + b3ListLen stack + 6 ≤
          blake3FastBudget 0 (b3ListLen bs) (b3ListLen stack) - 1 := by
        unfold blake3FastBudget; split <;> omega
      exact (IxCC.Fir.run_mono concreteBlake3LinearFirProg 15 [bs, vcc, cv, stack]).ok hle h15
    | succ fuel' =>
      have hne0 : Nat.beq (fuel' + 1) 0 = false := rfl
      simp only [hne0, Bool.false_eq_true, ↓reduceIte] at h ⊢
      rw [IxCC.Fir.eval_bindCall] at h ⊢
      simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert,
        IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok] at h ⊢
      cases hc6 : IxCC.Fir.evalCall concreteBlake3LinearFirProg k' 6 [bs] with
      | timeout | resource _ | trap | stuck => rw [hc6] at h; cases h
      | ok rest =>
        rw [hc6, IxCC.Sem.Result.bind_ok] at h
        have hBge6 : 6 ≤ blake3FastBudget (fuel' + 1) (b3ListLen bs) (b3ListLen stack) - 1 := by
          unfold blake3FastBudget; split <;> omega
        have hc6' := (IxCC.Fir.run_mono concreteBlake3LinearFirProg 6 [bs]).ok
          (by omega : 3 ≤ blake3FastBudget (fuel' + 1) (b3ListLen bs) (b3ListLen stack) - 1) (b3_compress_dag (d := 3) rfl hc6)
        rw [← IxCC.Fir.run_eq, hc6', IxCC.Sem.Result.bind_ok]
        have hRestLen : b3ListLen rest = b3ListLen bs - 64 := b3_takeBlock64_len hc6
        rcases b3_case_nilCons_inv (v := rest) (by simp [IxCC.Src.NatMap.get?_insert_self]) h with
          ⟨c, fs, rfl, hk, hN⟩ | ⟨c, fs, rfl, hk, hC⟩
        · rw [b3_case_nil_key (by simp [IxCC.Src.NatMap.get?_insert_self]; rfl) hk]
          rw [firEval_tcall (vs := [cv, stack])
                (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert])] at hN ⊢
          have h14 := b3_compress_finishFinalBlock hN
          have hle : b3ListLen stack + 5 ≤
              blake3FastBudget (fuel' + 1) (b3ListLen bs) (b3ListLen stack) - 1 := by
            unfold blake3FastBudget; split <;> omega
          exact (IxCC.Fir.run_mono concreteBlake3LinearFirProg 14 [cv, stack]).ok hle h14
        · rw [b3_case_cons_key (by simp [IxCC.Src.NatMap.get?_insert_self]; rfl) hk]
          obtain ⟨restTl, hRestTl, hC⟩ := b3_bind_proj_cons_inv (by simp [IxCC.Src.NatMap.get?_insert_self]; rfl) hk hC
          rw [firEval_bind_proj (by simp [IxCC.Src.NatMap.get?_insert_self]) hk hRestTl]
          have hRestPos : 1 ≤ b3ListLen (.ctor c fs) := by
            rw [b3ListLen_cons_step hk hRestTl]; omega
          rw [IxCC.Fir.eval_bindCall] at hC ⊢
          simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert,
            IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok] at hC ⊢
          cases hc8 : IxCC.Fir.evalCall concreteBlake3LinearFirProg k' 8 [cv] with
          | timeout | resource _ | trap | stuck => rw [hc8] at hC; cases hC
          | ok cOut =>
            rw [hc8, IxCC.Sem.Result.bind_ok] at hC
            have hc8' := (IxCC.Fir.run_mono concreteBlake3LinearFirProg 8 [cv]).ok
              (by omega : 3 ≤ blake3FastBudget (fuel' + 1) (b3ListLen bs) (b3ListLen stack) - 1) (b3_compress_dag (d := 3) rfl hc8)
            rw [← IxCC.Fir.run_eq, hc8', IxCC.Sem.Result.bind_ok]
            obtain ⟨cc, _, rfl, _⟩ := b3_bind_natPrim2_inv (va := vcc) (vb := .lit (.nat 1))
              (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl (by intro _ hc; cases hc) hC
            rw [firEval_bind_prim (evalRhs_natAdd (m := cc) (n := 1)
                  (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)] at hC ⊢
            rw [IxCC.Fir.eval_bindCall] at hC ⊢
            simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert,
              IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok] at hC ⊢
            cases hc12 : IxCC.Fir.evalCall concreteBlake3LinearFirProg k' 12 [.lit (.nat (cc + 1)), cOut, stack] with
            | timeout | resource _ | trap | stuck => rw [hc12] at hC; cases hC
            | ok stack' =>
              rw [hc12, IxCC.Sem.Result.bind_ok] at hC
              have h12 := b3_compress_mergeLoop hc12
              change IxCC.Fir.run concreteBlake3LinearFirProg (b3ListLen stack + 5) 12 [.lit (.nat (cc + 1)), cOut, stack] = .ok stack' at h12
              have h12Le : b3ListLen stack + 5 ≤
                  blake3FastBudget (fuel' + 1) (b3ListLen bs) (b3ListLen stack) - 1 := by
                unfold blake3FastBudget; split <;> omega
              have h12' := (IxCC.Fir.run_mono concreteBlake3LinearFirProg 12 [.lit (.nat (cc + 1)), cOut, stack]).ok h12Le h12
              rw [← IxCC.Fir.run_eq, h12', IxCC.Sem.Result.bind_ok]
              rw [firEval_bind_prim (evalRhs_natSub (m := fuel' + 1) (n := 1)
                    (by simp [Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl)] at hC ⊢
              rw [firEval_tcall (vs := [.lit (.nat fuel'), .ctor c fs, .lit (.nat (cc + 1)), cOut, stack'])
                    (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert])] at hC ⊢
              have hstLe : b3ListLen stack' ≤ b3ListLen stack + 1 := b3_mergeLoop_len_le k' _ _ _ _ hc12
              have ih := b3_compress_hashBlockFast_aux k' (.lit (.nat fuel')) (.ctor c fs)
                (.lit (.nat (cc + 1))) cOut stack' w hC
              have hRecLe : blake3FastBudget fuel' (b3ListLen (.ctor c fs)) (b3ListLen stack') ≤
                  blake3FastBudget (fuel' + 1) (b3ListLen bs) (b3ListLen stack) - 1 := by
                have hgt64 : 64 < b3ListLen bs := by omega
                rw [hRestLen]
                unfold blake3FastBudget
                split <;> split <;> omega
              change IxCC.Fir.run concreteBlake3LinearFirProg
                (blake3FastBudget fuel' (b3ListLen (.ctor c fs)) (b3ListLen stack')) 16
                [.lit (.nat fuel'), .ctor c fs, .lit (.nat (cc + 1)), cOut, stack'] = .ok w at ih
              exact (IxCC.Fir.run_mono concreteBlake3LinearFirProg 16
                [.lit (.nat fuel'), .ctor c fs, .lit (.nat (cc + 1)), cOut, stack']).ok hRecLe ih

private theorem b3_compress_hashBlockFast {kAny : Nat} {args : List Val} {w : Val}
    (h : IxCC.Fir.run concreteBlake3LinearFirProg kAny 16 args = .ok w) :
    IxCC.Fir.run concreteBlake3LinearFirProg
      (blake3FastBudget (b3NatVal (args.getD 0 .erased)) (b3ListLen (args.getD 1 .erased))
        (b3ListLen (args.getD 4 .erased)))
      16 args = .ok w := by
  have hfun : concreteBlake3LinearFirProg.fun? 16 =
      some (mkConcreteFun 16 [(0, .word), (1, .obj), (2, .word), (3, .obj), (4, .obj)]
        (.bind 5 (.prim .natBeq [.var 0, .lit (.nat 0)])
          (.case 5
            [ .mk concreteCTrue.key (.tcall 15 [.var 1, .var 2, .var 3, .var 4])
            , .mk concreteCFalse.key
                (.bind 6 (.call 6 [.var 1])
                  (.case 6
                    [ .mk concreteCNil.key (.tcall 14 [.var 3, .var 4])
                    , .mk concreteCCons.key
                        (.bind 11 (.proj 6 concreteCCons.key 1)
                          (.bind 7 (.call 8 [.var 3])
                            (.bind 8 (.prim .natAdd [.var 2, .lit (.nat 1)])
                              (.bind 9 (.call 12 [.var 8, .var 7, .var 4])
                                (.bind 10 (.prim .natSub [.var 0, .lit (.nat 1)])
                                  (.tcall 16 [.var 10, .var 6, .var 8, .var 7, .var 9])))))) ]
                    none)) ]
            none))) := by rfl
  match args with
  | [vFuel, bs, vcc, cv, stack] => exact b3_compress_hashBlockFast_aux kAny vFuel bs vcc cv stack w h
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    rw [IxCC.Fir.run_eq, IxCC.Fir.evalCall_of _ _ hfun] at h
    simp [IxCC.Fir.callFun, mkConcreteFun] at h

private theorem b3_compress_hashWords {kAny : Nat} {args : List Val} {w : Val}
    (h : IxCC.Fir.run concreteBlake3LinearFirProg kAny 17 args = .ok w) :
    IxCC.Fir.run concreteBlake3LinearFirProg
      (blake3FastBudget natLimit (b3ListLen (args.getD 0 .erased)) 0 + 1)
      17 args = .ok w := by
  have hfun : concreteBlake3LinearFirProg.fun? 17 =
      some (mkConcreteFun 17 [(0, .obj)]
        (.bind 1 (.ctor concreteCDigestWords (List.replicate 8 (.lit (.nat 0))))
          (.bind 2 (.ctor concreteCNil [])
            (.tcall 16 [.lit (.nat natLimit), .var 0, .lit (.nat 0), .var 1, .var 2])))) := by rfl
  match args with
  | [bs] =>
    cases kAny with
    | zero =>
      rw [IxCC.Fir.run_eq, IxCC.Fir.evalCall_of _ _ hfun] at h
      simp [IxCC.Fir.callFun, mkConcreteFun] at h
    | succ k' =>
      rw [firRun_unfold hfun rfl] at h ⊢
      dsimp only [mkConcreteFun, List.map, IxCC.Fir.bindAll] at h ⊢
      rw [firEval_bind_ctor (vs := List.replicate 8 (.lit (.nat 0))) rfl rfl] at h ⊢
      rw [firEval_bind_ctor (vs := []) rfl rfl] at h ⊢
      rw [firEval_tcall (vs := [.lit (.nat natLimit), bs, .lit (.nat 0),
              .ctor concreteCDigestWords (List.replicate 8 (.lit (.nat 0))), .ctor concreteCNil []])
            (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert])] at h ⊢
      have h16 := b3_compress_hashBlockFast_aux k' (.lit (.nat natLimit)) bs (.lit (.nat 0))
        (.ctor concreteCDigestWords (List.replicate 8 (.lit (.nat 0)))) (.ctor concreteCNil []) w h
      have hnil0 : b3ListLen (.ctor concreteCNil []) = 0 := b3ListLen_nil rfl
      simpa [b3NatVal, hnil0] using h16
  | [] | _ :: _ :: _ =>
    rw [IxCC.Fir.run_eq, IxCC.Fir.evalCall_of _ _ hfun] at h
    simp [IxCC.Fir.callFun, mkConcreteFun] at h

private theorem b3_compress_hash {kAny : Nat} {args : List Val} {w : Val}
    (h : IxCC.Fir.run concreteBlake3LinearFirProg kAny 18 args = .ok w) :
    IxCC.Fir.run concreteBlake3LinearFirProg
      (blake3FastBudget natLimit (b3ListLen (args.getD 0 .erased)) 0 + 2)
      18 args = .ok w := by
  have hfun : concreteBlake3LinearFirProg.fun? 18 =
      some (mkConcreteFun 18 [(0, .obj)]
        (.bind 1 (.call 17 [.var 0])
          (.bind 2 (.ctor concreteCNil [])
            (.tcall 11 [.var 1, .var 2])))) := by rfl
  match args with
  | [bs] =>
    cases kAny with
    | zero =>
      rw [IxCC.Fir.run_eq, IxCC.Fir.evalCall_of _ _ hfun] at h
      simp [IxCC.Fir.callFun, mkConcreteFun] at h
    | succ k' =>
      rw [firRun_unfold hfun rfl] at h ⊢
      dsimp only [mkConcreteFun, List.map, IxCC.Fir.bindAll] at h ⊢
      rw [IxCC.Fir.eval_bindCall] at h ⊢
      simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert,
        IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok] at h ⊢
      cases hc17 : IxCC.Fir.evalCall concreteBlake3LinearFirProg k' 17 [bs] with
      | timeout | resource _ | trap | stuck => rw [hc17] at h; cases h
      | ok dw =>
        rw [hc17, IxCC.Sem.Result.bind_ok] at h
        have h17 := b3_compress_hashWords hc17
        dsimp only [List.getD, List.getElem?_cons_zero, Option.getD_some] at h17
        rw [← IxCC.Fir.run_eq, h17, IxCC.Sem.Result.bind_ok]
        rw [firEval_bind_ctor (vs := []) rfl rfl] at h ⊢
        rw [firEval_tcall (vs := [dw, .ctor concreteCNil []])
              (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert])] at h ⊢
        exact (IxCC.Fir.run_mono concreteBlake3LinearFirProg 11 [dw, .ctor concreteCNil []]).ok
          (by unfold blake3FastBudget; split <;> omega) (b3_compress_dag (d := 1) rfl h)
  | [] | _ :: _ :: _ =>
    rw [IxCC.Fir.run_eq, IxCC.Fir.evalCall_of _ _ hfun] at h
    simp [IxCC.Fir.callFun, mkConcreteFun] at h

private theorem b3_compress_hashLeaf33 {kAny : Nat} {args : List Val} {w : Val}
    (h : IxCC.Fir.run concreteBlake3LinearFirProg kAny 19 args = .ok w) :
    IxCC.Fir.run concreteBlake3LinearFirProg 9 19 args = .ok w := by
  have hfun : concreteBlake3LinearFirProg.fun? 19 =
      some (mkConcreteFun 19 [(0, .obj)]
        (.bind 1 (.ctor concreteCNil [])
          (.bind 2 (.call 11 [.var 0, .var 1])
            (.bind 3 (.ctor concreteCCons [.lit (.nat 0), .var 2])
              (.tcall 17 [.var 3]))))) := by rfl
  match args with
  | [d] =>
    cases kAny with
    | zero =>
      rw [IxCC.Fir.run_eq, IxCC.Fir.evalCall_of _ _ hfun] at h
      simp [IxCC.Fir.callFun, mkConcreteFun] at h
    | succ k' =>
      rw [firRun_unfold hfun rfl] at h ⊢
      dsimp only [mkConcreteFun, List.map, IxCC.Fir.bindAll] at h ⊢
      rw [firEval_bind_ctor (vs := []) rfl rfl] at h ⊢
      rw [IxCC.Fir.eval_bindCall] at h ⊢
      simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert,
        IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok] at h ⊢
      cases hc11 : IxCC.Fir.evalCall concreteBlake3LinearFirProg k' 11 [d, .ctor concreteCNil []] with
      | timeout | resource _ | trap | stuck => rw [hc11] at h; cases h
      | ok bs32 =>
        rw [hc11, IxCC.Sem.Result.bind_ok] at h
        have h11' := (IxCC.Fir.run_mono concreteBlake3LinearFirProg 11 [d, .ctor concreteCNil []]).ok
          (by omega : 1 ≤ 8) (b3_compress_dag (d := 1) rfl hc11)
        rw [← IxCC.Fir.run_eq, h11', IxCC.Sem.Result.bind_ok]
        rw [firEval_bind_ctor (vs := [.lit (.nat 0), bs32])
              (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl] at h ⊢
        rw [firEval_tcall (vs := [.ctor concreteCCons [.lit (.nat 0), bs32]])
              (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert])] at h ⊢
        have hlen32 : b3ListLen bs32 = 32 := by
          have := b3_prependDigestWords_len hc11
          rw [b3ListLen_nil rfl] at this; omega
        have hlen33 : b3ListLen (.ctor concreteCCons [.lit (.nat 0), bs32]) = 33 := by
          rw [b3ListLen_ctor_cons, hlen32]
        have h17 := b3_compress_hashWords h
        have hB8 : blake3FastBudget natLimit (b3ListLen (.ctor concreteCCons [.lit (.nat 0), bs32])) 0 + 1 = 8 := by
          rw [hlen33]; unfold blake3FastBudget natLimit; decide
        simpa [hB8] using h17
  | [] | _ :: _ :: _ =>
    rw [IxCC.Fir.run_eq, IxCC.Fir.evalCall_of _ _ hfun] at h
    simp [IxCC.Fir.callFun, mkConcreteFun] at h

private theorem b3_compress_hashNode65 {kAny : Nat} {args : List Val} {w : Val}
    (h : IxCC.Fir.run concreteBlake3LinearFirProg kAny 20 args = .ok w) :
    IxCC.Fir.run concreteBlake3LinearFirProg 11 20 args = .ok w := by
  have hfun : concreteBlake3LinearFirProg.fun? 20 =
      some (mkConcreteFun 20 [(0, .obj), (1, .obj)]
        (.bind 2 (.ctor concreteCNil [])
          (.bind 3 (.call 11 [.var 1, .var 2])
            (.bind 4 (.call 11 [.var 0, .var 3])
              (.bind 5 (.ctor concreteCCons [.lit (.nat 1), .var 4])
                (.tcall 17 [.var 5])))))) := by rfl
  match args with
  | [dL, dR] =>
    cases kAny with
    | zero =>
      rw [IxCC.Fir.run_eq, IxCC.Fir.evalCall_of _ _ hfun] at h
      simp [IxCC.Fir.callFun, mkConcreteFun] at h
    | succ k' =>
      rw [firRun_unfold hfun rfl] at h ⊢
      dsimp only [mkConcreteFun, List.map, IxCC.Fir.bindAll] at h ⊢
      rw [firEval_bind_ctor (vs := []) rfl rfl] at h ⊢
      rw [IxCC.Fir.eval_bindCall] at h ⊢
      simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert,
        IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok] at h ⊢
      cases hc11a : IxCC.Fir.evalCall concreteBlake3LinearFirProg k' 11 [dR, .ctor concreteCNil []] with
      | timeout | resource _ | trap | stuck => rw [hc11a] at h; cases h
      | ok bs32 =>
        rw [hc11a, IxCC.Sem.Result.bind_ok] at h
        have h11a' := (IxCC.Fir.run_mono concreteBlake3LinearFirProg 11 [dR, .ctor concreteCNil []]).ok
          (by omega : 1 ≤ 10) (b3_compress_dag (d := 1) rfl hc11a)
        rw [← IxCC.Fir.run_eq, h11a', IxCC.Sem.Result.bind_ok]
        rw [IxCC.Fir.eval_bindCall] at h ⊢
        simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert,
          IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok] at h ⊢
        cases hc11b : IxCC.Fir.evalCall concreteBlake3LinearFirProg k' 11 [dL, bs32] with
        | timeout | resource _ | trap | stuck => rw [hc11b] at h; cases h
        | ok bs64 =>
          rw [hc11b, IxCC.Sem.Result.bind_ok] at h
          have h11b' := (IxCC.Fir.run_mono concreteBlake3LinearFirProg 11 [dL, bs32]).ok
            (by omega : 1 ≤ 10) (b3_compress_dag (d := 1) rfl hc11b)
          rw [← IxCC.Fir.run_eq, h11b', IxCC.Sem.Result.bind_ok]
          rw [firEval_bind_ctor (vs := [.lit (.nat 1), bs64])
                (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert]) rfl] at h ⊢
          rw [firEval_tcall (vs := [.ctor concreteCCons [.lit (.nat 1), bs64]])
                (by simp [IxCC.Fir.evalArgs, Arg.eval, IxCC.Src.NatMap.get?_insert])] at h ⊢
          have hlen32 : b3ListLen bs32 = 32 := by
            have := b3_prependDigestWords_len hc11a
            rw [b3ListLen_nil rfl] at this; omega
          have hlen64 : b3ListLen bs64 = 64 := by
            have := b3_prependDigestWords_len hc11b
            rw [hlen32] at this; omega
          have hlen65 : b3ListLen (.ctor concreteCCons [.lit (.nat 1), bs64]) = 65 := by
            rw [b3ListLen_ctor_cons, hlen64]
          have h17 := b3_compress_hashWords h
          have hB10 : blake3FastBudget natLimit (b3ListLen (.ctor concreteCCons [.lit (.nat 1), bs64])) 0 + 1 = 10 := by
            rw [hlen65]; unfold blake3FastBudget natLimit; decide
          simpa [hB10] using h17
  | [] | [_] | _ :: _ :: _ :: _ =>
    rw [IxCC.Fir.run_eq, IxCC.Fir.evalCall_of _ _ hfun] at h
    simp [IxCC.Fir.callFun, mkConcreteFun] at h

private theorem concreteBlake3LinearFirProg_fun?_none_of_ge {f : Nat} (hf : 21 ≤ f) :
    concreteBlake3LinearFirProg.fun? f = none := by
  dsimp only [IxCC.Fir.Program.fun?, concreteBlake3LinearFirProg]
  rw [IxCC.Src.NatMap.get?_insert_ne _ _ (show f ≠ 20 by omega)]
  rw [IxCC.Src.NatMap.get?_insert_ne _ _ (show f ≠ 19 by omega)]
  rw [IxCC.Src.NatMap.get?_insert_ne _ _ (show f ≠ 18 by omega)]
  rw [IxCC.Src.NatMap.get?_insert_ne _ _ (show f ≠ 17 by omega)]
  rw [IxCC.Src.NatMap.get?_insert_ne _ _ (show f ≠ 16 by omega)]
  rw [IxCC.Src.NatMap.get?_insert_ne _ _ (show f ≠ 15 by omega)]
  rw [IxCC.Src.NatMap.get?_insert_ne _ _ (show f ≠ 14 by omega)]
  rw [IxCC.Src.NatMap.get?_insert_ne _ _ (show f ≠ 13 by omega)]
  rw [IxCC.Src.NatMap.get?_insert_ne _ _ (show f ≠ 12 by omega)]
  rw [IxCC.Src.NatMap.get?_insert_ne _ _ (show f ≠ 11 by omega)]
  rw [IxCC.Src.NatMap.get?_insert_ne _ _ (show f ≠ 10 by omega)]
  rw [IxCC.Src.NatMap.get?_insert_ne _ _ (show f ≠ 9 by omega)]
  rw [IxCC.Src.NatMap.get?_insert_ne _ _ (show f ≠ 8 by omega)]
  rw [IxCC.Src.NatMap.get?_insert_ne _ _ (show f ≠ 7 by omega)]
  rw [IxCC.Src.NatMap.get?_insert_ne _ _ (show f ≠ 6 by omega)]
  rw [IxCC.Src.NatMap.get?_insert_ne _ _ (show f ≠ 5 by omega)]
  rw [IxCC.Src.NatMap.get?_insert_ne _ _ (show f ≠ 4 by omega)]
  rw [IxCC.Src.NatMap.get?_insert_ne _ _ (show f ≠ 3 by omega)]
  rw [IxCC.Src.NatMap.get?_insert_ne _ _ (show f ≠ 2 by omega)]
  rw [IxCC.Src.NatMap.get?_insert_ne _ _ (show f ≠ 1 by omega)]
  rw [IxCC.Src.NatMap.get?_insert_ne _ _ (show f ≠ 0 by omega)]
  rfl

/-- Unified multi-level Fir call-depth budget for ALL 21 functions of `concreteBlake3LinearFirProg`
(12 DAG helpers + 2 stack loops + 3 nested loops + all 4 `Blake3Linear` certified-binding entrypoints). -/
def concreteBlake3LinearBudget (f : FunId) (args : List Val) : Nat :=
  match f with
  | 0 | 1 | 2 | 3 | 4 | 11 => 1
  | 5 | 7 => 2
  | 6 | 8 => 3
  | 9 | 10 => 4
  | 12 => b3ListLen (args.getD 2 .erased) + 5
  | 13 => b3ListLen (args.getD 2 .erased) + 5
  | 14 => b3ListLen (args.getD 1 .erased) + 5
  | 15 => 2 * b3ListLen (args.getD 0 .erased) + b3ListLen (args.getD 3 .erased) + 6
  | 16 => blake3FastBudget (b3NatVal (args.getD 0 .erased)) (b3ListLen (args.getD 1 .erased))
            (b3ListLen (args.getD 4 .erased))
  | 17 => blake3FastBudget natLimit (b3ListLen (args.getD 0 .erased)) 0 + 1
  | 18 => blake3FastBudget natLimit (b3ListLen (args.getD 0 .erased)) 0 + 2
  | 19 => 9
  | 20 => 11
  | _ => 1

/-- **Complete Multi-Level `FirCallBudget` Witness for `concreteBlake3LinearFirProg`:**
combines kernel-checked `checkDepthTable` (`0..11`), kernel-checked `checkStructRecFun` (`12..13`),
and multi-level nested loop compression (`14..20`) for all 4 `Blake3Linear` certified bindings! -/
theorem concreteBlake3LinearFirProg_callBudget :
    IxCC.Fir.FirCallBudget concreteBlake3LinearFirProg concreteBlake3LinearBudget where
  pos {f args _ _} _ := by
    match f with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 19 | 20 =>
      simp only [concreteBlake3LinearBudget]; omega
    | 16 =>
      simp only [concreteBlake3LinearBudget, blake3FastBudget]; split <;> omega
    | 17 =>
      simp only [concreteBlake3LinearBudget, blake3FastBudget]; split <;> omega
    | 18 =>
      simp only [concreteBlake3LinearBudget, blake3FastBudget]; split <;> omega
    | _ + 21 =>
      simp only [concreteBlake3LinearBudget]; omega
  step b _ {f args kAny w} hEq h := by
    match f with
    | 0 | 1 | 2 | 3 | 4 | 11 =>
      have hb : 1 = b := by simpa [concreteBlake3LinearBudget] using hEq
      subst hb; exact b3_compress_dag (d := 1) rfl h
    | 5 | 7 =>
      have hb : 2 = b := by simpa [concreteBlake3LinearBudget] using hEq
      subst hb; exact b3_compress_dag (d := 2) rfl h
    | 6 | 8 =>
      have hb : 3 = b := by simpa [concreteBlake3LinearBudget] using hEq
      subst hb; exact b3_compress_dag (d := 3) rfl h
    | 9 | 10 =>
      have hb : 4 = b := by simpa [concreteBlake3LinearBudget] using hEq
      subst hb; exact b3_compress_dag (d := 4) rfl h
    | 12 =>
      have hb : b3ListLen (args.getD 2 .erased) + 5 = b := by simpa [concreteBlake3LinearBudget] using hEq
      subst hb; exact b3_compress_mergeLoop h
    | 13 =>
      have hb : b3ListLen (args.getD 2 .erased) + 5 = b := by simpa [concreteBlake3LinearBudget] using hEq
      subst hb; exact b3_compress_finalizeStack h
    | 14 =>
      have hb : b3ListLen (args.getD 1 .erased) + 5 = b := by simpa [concreteBlake3LinearBudget] using hEq
      subst hb; exact b3_compress_finishFinalBlock h
    | 15 =>
      have hb : 2 * b3ListLen (args.getD 0 .erased) + b3ListLen (args.getD 3 .erased) + 6 = b := by
        simpa [concreteBlake3LinearBudget] using hEq
      subst hb; exact b3_compress_hashByteLoop h
    | 16 =>
      have hb : blake3FastBudget (b3NatVal (args.getD 0 .erased)) (b3ListLen (args.getD 1 .erased))
          (b3ListLen (args.getD 4 .erased)) = b := by simpa [concreteBlake3LinearBudget] using hEq
      subst hb; exact b3_compress_hashBlockFast h
    | 17 =>
      have hb : blake3FastBudget natLimit (b3ListLen (args.getD 0 .erased)) 0 + 1 = b := by
        simpa [concreteBlake3LinearBudget] using hEq
      subst hb; exact b3_compress_hashWords h
    | 18 =>
      have hb : blake3FastBudget natLimit (b3ListLen (args.getD 0 .erased)) 0 + 2 = b := by
        simpa [concreteBlake3LinearBudget] using hEq
      subst hb; exact b3_compress_hash h
    | 19 =>
      have hb : 9 = b := by simpa [concreteBlake3LinearBudget] using hEq
      subst hb; exact b3_compress_hashLeaf33 h
    | 20 =>
      have hb : 11 = b := by simpa [concreteBlake3LinearBudget] using hEq
      subst hb; exact b3_compress_hashNode65 h
    | n + 21 =>
      have hnone := concreteBlake3LinearFirProg_fun?_none_of_ge (Nat.le_add_left 21 n)
      unfold IxCC.Fir.evalCall at h
      rw [hnone] at h
      cases h

/-- Linear clock-bound corollaries for all 4 `Blake3Linear` entrypoints in `concreteBlake3LinearFirProg`
for every `d' < natLimit` (`= 2^56`) and `bytes.length ≤ 64 * (d' + 1)`. -/
theorem concreteBlake3LinearBudget_all4_linear (d' : Nat) (hd' : d' < natLimit)
    (bs : List UInt8) (hlen : bs.length ≤ 64 * (d' + 1)) (d dL dR : Val) :
    concreteBlake3LinearBudget 17 [firByteList concreteCNil concreteCCons bs] ≤
      IxCC.Recheck.linearClock 1 8 d' ∧
    concreteBlake3LinearBudget 18 [firByteList concreteCNil concreteCCons bs] ≤
      IxCC.Recheck.linearClock 1 9 d' ∧
    concreteBlake3LinearBudget 19 [d] ≤ 137 ∧
    concreteBlake3LinearBudget 20 [dL, dR] ≤ 138 := by
  have hlenV : b3ListLen (firByteList concreteCNil concreteCCons bs) = bs.length :=
    valMeasure_firByteList concreteBlake3LinearFirProg.known (by decide) bs
  have hle : bs.length ≤ 64 * natLimit := by omega
  refine ⟨?_, ?_, by simp [concreteBlake3LinearBudget], by simp [concreteBlake3LinearBudget]⟩
  · simp only [concreteBlake3LinearBudget, List.getD, List.getElem?_cons_zero, Option.getD_some,
      hlenV, blake3FastBudget, hle, ↓reduceIte, IxCC.Recheck.linearClock]
    omega
  · simp only [concreteBlake3LinearBudget, List.getD, List.getElem?_cons_zero, Option.getD_some,
      hlenV, blake3FastBudget, hle, ↓reduceIte, IxCC.Recheck.linearClock]
    omega

/-- **End-to-End `Recheck.runFir` + `Src.run` Lifting for `concreteBlake3LinearFirProg`
(ZERO `hLamClk` / `hAnfClk` / `hTermAtDepth`):** any certified front run producing
`f.fir = concreteBlake3LinearFirProg` lifts all 4 BLAKE3 entrypoints directly from `Src.run`
into `Fir.run` at exact `concreteBlake3LinearBudget`! -/
theorem concreteBlake3LinearFirProg_frontFir_forward_eq
    {cfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {f : IxCC.Recheck.FrontFir} (hf : IxCC.Recheck.runFir cfg Psrc c = .ok f)
    (hFirEq : f.fir = concreteBlake3LinearFirProg)
    {idx : Nat} {addr : IxCC.Ixon.Address} {root : IxCC.Src.CId} {g : FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root))
    (hexp : f.fir.exports[idx]? = some g)
    {srcArgs : List IxCC.Src.Value} {firArgs : List Val}
    (hargs : IxCC.Recheck.StructuredArgs f srcArgs firArgs)
    (hexact : IxCC.Recheck.ExactDeclaredFO f.src idx firArgs.length)
    {kSrc : Nat} {vSrc : IxCC.Src.Value} (hSrcRun : IxCC.Src.run f.src kSrc root srcArgs = .ok vSrc)
    {firOut : Val} {o : IxCC.Sem.Obs}
    (hv : ∃ vAnf0, IxCC.Fir.Proof.VR f.anf vAnf0 firOut)
    (hoSrc : f.srcObs vSrc = some o) (hoOut : IxCC.Fir.obsV firOut = some o)
    {bindSlope bindSlack d' : Nat}
    (hBound : concreteBlake3LinearBudget g firArgs ≤ IxCC.Recheck.linearClock bindSlope bindSlack d') :
    ∃ kFir,
      kFir ≤ IxCC.Recheck.linearClock bindSlope bindSlack d' ∧
      IxCC.Fir.run f.fir kFir g firArgs = .ok firOut :=
  IxCC.Recheck.front_fir_forward_of_budget_eq hf hsrc hexp hargs hexact
    (hFirEq ▸ concreteBlake3LinearFirProg_callBudget) hSrcRun hv hoSrc hoOut hBound

end ClockedFrontBoundsBlake3Linear

/-! ### Subsection 6.3: Zero-`hLamClk`/`hAnfClk`/`hTermAtDepth` `ClockedFrontBounds` → `CertifiedBindingEntry` & `CertifiedBindings23Cert` (All 23/23 Bindings) -/

section ClockedFrontBoundsCertified23

variable {F : Type} [Field F] [DecidableEq F]

/-- Pure source-level forward evaluation witness for an exported root `idx` → `g` under
`IxCC.Recheck.runFir cfg Psrc c = .ok f`: relates `firArgs` and `firOut` solely through
`IxCC.Src.run` + `StructuredArgs` + `ExactDeclaredFO` + `VR`/`obsV`, with **ZERO** `hLamClk`,
**ZERO** `hAnfClk`, and **ZERO** `hTermAtDepth` assumptions. -/
def FrontFirSrcRunEq (f : IxCC.Recheck.FrontFir) (idx : Nat) (root : IxCC.Src.CId)
    (firArgs : List Val) (firOut : Val) : Prop :=
  ∃ (srcArgs : List IxCC.Src.Value) (kSrc : Nat) (vSrc : IxCC.Src.Value) (o : IxCC.Sem.Obs),
    IxCC.Recheck.StructuredArgs f srcArgs firArgs ∧
    IxCC.Recheck.ExactDeclaredFO f.src idx firArgs.length ∧
    IxCC.Src.run f.src kSrc root srcArgs = .ok vSrc ∧
    (∃ vAnf0, IxCC.Fir.Proof.VR f.anf vAnf0 firOut) ∧
    f.srcObs vSrc = some o ∧
    IxCC.Fir.obsV firOut = some o

/-- **Combinator 1 (`checkDepthTable` → exact `hBody`, ZERO `hLamClk`/`hAnfClk`):**
lifts any decidable static call-depth certificate `checkDepthTable f.fir table = true` with
`lookupDepth table g = some D` (`D ≤ slack`) into `CertifiedBindingEntry`'s exact O(1) `hBody`. -/
theorem frontFir_hBody_of_checkDepthTable
    {cfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {f : IxCC.Recheck.FrontFir} (hf : IxCC.Recheck.runFir cfg Psrc c = .ok f)
    {idx : Nat} {addr : IxCC.Ixon.Address} {root : IxCC.Src.CId} {g : FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root))
    (hexp : f.fir.exports[idx]? = some g)
    {table : List (FunId × Nat)} {D slack : Nat}
    (hTab : IxCC.Fir.checkDepthTable f.fir table = true)
    (hLookup : IxCC.Fir.lookupDepth table g = some D)
    (hD : D ≤ slack)
    {firArgs : List Val} {firOut : Val}
    (hSpec : FrontFirSrcRunEq f idx root firArgs firOut) :
    ∃ k, k ≤ slack ∧ IxCC.Fir.run f.fir k g firArgs = .ok firOut := by
  obtain ⟨srcArgs, kSrc, vSrc, o, hargs, hexact, hSrcRun, ⟨vAnf0, hvrOut⟩, hoSrc, hoOut⟩ := hSpec
  obtain ⟨_, w, hFir, hvrW, _, hObsEq, -⟩ :=
    IxCC.Recheck.front_fir_forward_staticDepth hf hsrc hexp hargs hexact hTab hLookup hSrcRun
  have hoW : IxCC.Fir.obsV w = some o := hObsEq.symm.trans hoSrc
  have hwEq : w = firOut := IxCC.Fir.Proof.vr_obsV_injective hvrW hvrOut hoW hoOut
  exact ⟨D, hD, hwEq ▸ hFir⟩

/-- **Combinator 2 (`checkStructRecFun` → exact linear `hBody`, ZERO `hLamClk`/`hAnfClk`):**
lifts any decidable structural-recursion certificate `checkStructRecFun` into
`CertifiedBindingEntry`'s linear `hBody` at `(slope, slack)`. -/
theorem frontFir_hBody_of_checkStructRecFun
    {cfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {f : IxCC.Recheck.FrontFir} (hf : IxCC.Recheck.runFir cfg Psrc c = .ok f)
    {idx : Nat} {addr : IxCC.Ixon.Address} {root : IxCC.Src.CId} {g : FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root))
    (hexp : f.fir.exports[idx]? = some g)
    {table : List (FunId × Nat)} {paramIdx : Nat} {cKey : IxCC.Key.CtorKey} {recField H : Nat}
    (hTab : IxCC.Fir.checkDepthTable f.fir table = true)
    (hRec : IxCC.Fir.checkStructRecFun f.fir table g paramIdx cKey recField H = true)
    {firArgs : List Val} {firOut : Val}
    (hSpec : FrontFirSrcRunEq f idx root firArgs firOut)
    {slope slack d' : Nat}
    (hMeas : IxCC.Fir.valMeasure f.fir.known cKey recField (firArgs.getD paramIdx .erased) + H + 1 ≤
      (slope + 1) * (d' + 1) + slack) :
    ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧ IxCC.Fir.run f.fir k g firArgs = .ok firOut := by
  obtain ⟨srcArgs, kSrc, vSrc, o, hargs, hexact, hSrcRun, ⟨vAnf0, hvrOut⟩, hoSrc, hoOut⟩ := hSpec
  obtain ⟨_, w, hFir, hvrW, _, hObsEq, -⟩ :=
    IxCC.Recheck.front_fir_forward_structRec hf hsrc hexp hargs hexact hTab hRec hSrcRun
  have hoW : IxCC.Fir.obsV w = some o := hObsEq.symm.trans hoSrc
  have hwEq : w = firOut := IxCC.Fir.Proof.vr_obsV_injective hvrW hvrOut hoW hoOut
  exact ⟨_, hMeas, hwEq ▸ hFir⟩

/-- **Combinator 3 (`FirCallBudget` → exact `Fir.run f.fir k`, ZERO `hLamClk`/`hAnfClk`/`hTermAtDepth`):**
compresses any `FrontFir` + `Src.run` directly to any clock `k ≥ B g firArgs`. -/
theorem frontFir_run_at_callBudget
    {cfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {f : IxCC.Recheck.FrontFir} (hf : IxCC.Recheck.runFir cfg Psrc c = .ok f)
    {idx : Nat} {addr : IxCC.Ixon.Address} {root : IxCC.Src.CId} {g : FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root))
    (hexp : f.fir.exports[idx]? = some g)
    {B : FunId → List Val → Nat} (hB : IxCC.Fir.FirCallBudget f.fir B)
    {firArgs : List Val} {firOut : Val}
    (hSpec : FrontFirSrcRunEq f idx root firArgs firOut)
    {k : Nat} (hk : B g firArgs ≤ k) :
    IxCC.Fir.run f.fir k g firArgs = .ok firOut := by
  obtain ⟨srcArgs, kSrc, vSrc, o, hargs, hexact, hSrcRun, hv, hoSrc, hoOut⟩ := hSpec
  obtain ⟨kFir, hkLe, hRun⟩ :=
    IxCC.Recheck.front_fir_forward_of_budget_eq hf hsrc hexp hargs hexact hB hSrcRun hv hoSrc hoOut
      (bindSlope := 0) (bindSlack := B g firArgs) (d' := 0) (by unfold IxCC.Recheck.linearClock; omega)
  have hAtB : IxCC.Fir.run f.fir (B g firArgs) g firArgs = .ok firOut :=
    IxCC.Fir.fir_run_of_callBudget hB hRun
  exact (IxCC.Fir.run_mono f.fir g firArgs).ok hk hAtB

/-- **Combinator 4 (`FirCallBudget` → linear `hBody`, ZERO `hLamClk`/`hAnfClk`):** -/
theorem frontFir_hBody_of_callBudget
    {cfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {f : IxCC.Recheck.FrontFir} (hf : IxCC.Recheck.runFir cfg Psrc c = .ok f)
    {idx : Nat} {addr : IxCC.Ixon.Address} {root : IxCC.Src.CId} {g : FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root))
    (hexp : f.fir.exports[idx]? = some g)
    {B : FunId → List Val → Nat} (hB : IxCC.Fir.FirCallBudget f.fir B)
    {firArgs : List Val} {firOut : Val}
    (hSpec : FrontFirSrcRunEq f idx root firArgs firOut)
    {slope slack d' : Nat}
    (hBound : B g firArgs ≤ (slope + 1) * (d' + 1) + slack) :
    ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧ IxCC.Fir.run f.fir k g firArgs = .ok firOut :=
  ⟨B g firArgs, hBound, frontFir_run_at_callBudget hf hsrc hexp hB hSpec (Nat.le_refl _)⟩

/-- **Combinator 5 (`FirCallBudget` → constant-slack `hBody`, ZERO `hLamClk`/`hAnfClk`):** -/
theorem frontFir_hBody_of_callBudget_const
    {cfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {f : IxCC.Recheck.FrontFir} (hf : IxCC.Recheck.runFir cfg Psrc c = .ok f)
    {idx : Nat} {addr : IxCC.Ixon.Address} {root : IxCC.Src.CId} {g : FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root))
    (hexp : f.fir.exports[idx]? = some g)
    {B : FunId → List Val → Nat} (hB : IxCC.Fir.FirCallBudget f.fir B)
    {firArgs : List Val} {firOut : Val}
    (hSpec : FrontFirSrcRunEq f idx root firArgs firOut)
    {slack : Nat} (hBound : B g firArgs ≤ slack) :
    ∃ k, k ≤ slack ∧ IxCC.Fir.run f.fir k g firArgs = .ok firOut :=
  ⟨B g firArgs, hBound, frontFir_run_at_callBudget hf hsrc hexp hB hSpec (Nat.le_refl _)⟩

/-! #### 6.3a: All 15 O(1) `ixvm.prim.*` + `ixvm.bytes.*` `CertifiedBindingEntry` Builders via `checkDepthTable` (ZERO `hLamClk`/`hAnfClk`) -/

def clockedEntry_bitVecToNat
    {cfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {f : IxCC.Recheck.FrontFir} (hf : IxCC.Recheck.runFir cfg Psrc c = .ok f)
    {idx : Nat} {addr : IxCC.Ixon.Address} {root : IxCC.Src.CId} {g : FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root)) (hexp : f.fir.exports[idx]? = some g)
    {table : List (FunId × Nat)} {D : Nat}
    (hTab : IxCC.Fir.checkDepthTable f.fir table = true)
    (hLookup : IxCC.Fir.lookupDepth table g = some D)
    {cert : ShapeCert} {plan : BigNatPlan} {s : Generic.Source F} {wNm nNm : String}
    {slope slack maxDepth : Nat} {rW rN rOut : BigRep}
    (hD : D ≤ slack)
    (fc : Gadgets.FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (lW : LimbsBigInAdapter (F := F) f.fir cert plan s.world rW)
    (lN : LimbsBigInAdapter (F := F) f.fir cert plan s.world rN)
    (lOut : LimbsBigOutAdapter (F := F) f.fir cert plan s.world rOut)
    (hwn : wNm ≠ nNm)
    (hwf : WorldHasFn s.world (qualified (funName g)) [wNm, nNm]
      (lOut.wrapExpr (.call "KernelPrim::bitvec_to_nat" (some []) [lW.unwrapExpr wNm, lN.unwrapExpr nNm])))
    (hParam : ∀ fd, f.fir.fun? g = some fd → paramBigReps cert plan (bigFast f.fir cert) g fd = [rW, rN])
    (hRet : retBigRep cert plan (bigFast f.fir cert) g = rOut)
    (hSpec : ∀ w n, FrontFirSrcRunEq f idx root
      [.lit (.nat w), .lit (.nat n)] (.lit (.nat (Ix.Kernel.primBitVecToNat w n)))) :
    CertifiedBindingEntry f.fir cert plan s slope slack maxDepth .primBitVecToNat :=
  CertifiedBindingEntry.ofBitVecToNat fc hchk lW lN lOut hwn hwf hParam hRet
    fun w n => frontFir_hBody_of_checkDepthTable hf hsrc hexp hTab hLookup hD (hSpec w n)

def clockedEntry_bitVecUlt
    {cfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {f : IxCC.Recheck.FrontFir} (hf : IxCC.Recheck.runFir cfg Psrc c = .ok f)
    {idx : Nat} {addr : IxCC.Ixon.Address} {root : IxCC.Src.CId} {g : FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root)) (hexp : f.fir.exports[idx]? = some g)
    {table : List (FunId × Nat)} {D : Nat}
    (hTab : IxCC.Fir.checkDepthTable f.fir table = true)
    (hLookup : IxCC.Fir.lookupDepth table g = some D)
    {cert : ShapeCert} {plan : BigNatPlan} {s : Generic.Source F} {wNm lNm rNm : String}
    {slope slack maxDepth : Nat} {rW rL rR rOut : BigRep}
    (hD : D ≤ slack)
    (fc : Gadgets.FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (lW : LimbsBigInAdapter (F := F) f.fir cert plan s.world rW)
    (lL : LimbsBigInAdapter (F := F) f.fir cert plan s.world rL)
    (lR : LimbsBigInAdapter (F := F) f.fir cert plan s.world rR)
    (bOut : BoolBigOutAdapter (F := F) f.fir cert plan s.world rOut)
    (hwl : wNm ≠ lNm) (hwr : wNm ≠ rNm) (hlr : lNm ≠ rNm)
    (hwf : WorldHasFn s.world (qualified (funName g)) [wNm, lNm, rNm]
      (bOut.wrapExpr (.call "KernelPrim::bitvec_ult" (some [])
        [lW.unwrapExpr wNm, lL.unwrapExpr lNm, lR.unwrapExpr rNm])))
    (hParam : ∀ fd, f.fir.fun? g = some fd → paramBigReps cert plan (bigFast f.fir cert) g fd = [rW, rL, rR])
    (hRet : retBigRep cert plan (bigFast f.fir cert) g = rOut)
    (hSpec : ∀ w l r_, FrontFirSrcRunEq f idx root
      [.lit (.nat w), .lit (.nat l), .lit (.nat r_)] (bOut.firBool (Ix.Kernel.primBitVecUlt w l r_))) :
    CertifiedBindingEntry f.fir cert plan s slope slack maxDepth .primBitVecUlt :=
  CertifiedBindingEntry.ofBitVecUlt fc hchk lW lL lR bOut hwl hwr hlr hwf hParam hRet
    fun w l r_ => frontFir_hBody_of_checkDepthTable hf hsrc hexp hTab hLookup hD (hSpec w l r_)

def clockedEntry_byteCrumbs4
    {cfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {f : IxCC.Recheck.FrontFir} (hf : IxCC.Recheck.runFir cfg Psrc c = .ok f)
    {idx : Nat} {addr : IxCC.Ixon.Address} {root : IxCC.Src.CId} {g : FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root)) (hexp : f.fir.exports[idx]? = some g)
    {table : List (FunId × Nat)} {D : Nat}
    (hTab : IxCC.Fir.checkDepthTable f.fir table = true)
    (hLookup : IxCC.Fir.lookupDepth table g = some D)
    {cert : ShapeCert} {plan : BigNatPlan} {s : Generic.Source F} {argNm : String}
    {slope slack maxDepth : Nat} {rIn : Rep} {dOut idxC b : Nat} {cOut : CtorInfo}
    {entry : IxCC.Lam.CtorInfo}
    (hD : D ≤ slack)
    (fc : Gadgets.FieldCompatible F) (hchk : checkBytesPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) f.fir cert plan g)
    (hlay : QuadFieldLayout f.fir cert dOut cOut idxC entry b)
    (hIn : rIn = .w8 ∨ ∃ bIn, rIn = .nat bIn)
    (hwf : WorldHasFn s.world (qualified (funName g)) [argNm]
      (wrapQuadBody (F := F) dOut (Lower.ctorNameOf idxC cOut.key)
        (dataIsPtr f.fir cert (scanFeatures f.fir) dOut)
        (.call "BytesPrim::byte_crumbs4" (some []) [.var argNm])))
    (hParam : ∀ fd, f.fir.fun? g = some fd → funParamReps f.fir cert g fd = [rIn])
    (hRet : funRetRep f.fir cert g = .data dOut)
    (hSpec : ∀ n, n < 256 → FrontFirSrcRunEq f idx root
      [.lit (.nat n)] (firQuad4 cOut (n % 4) ((n / 4) % 4) ((n / 16) % 4) ((n / 64) % 4))) :
    CertifiedBindingEntry f.fir cert plan s slope slack maxDepth .bytesByteCrumbs4 :=
  CertifiedBindingEntry.ofByteCrumbs4 fc hchk hslots hlay hIn hwf hParam hRet
    fun n hn => frontFir_hBody_of_checkDepthTable hf hsrc hexp hTab hLookup hD (hSpec n hn)

def clockedEntry_digestWordsEq
    {cfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {f : IxCC.Recheck.FrontFir} (hf : IxCC.Recheck.runFir cfg Psrc c = .ok f)
    {idx : Nat} {addr : IxCC.Ixon.Address} {root : IxCC.Src.CId} {g : FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root)) (hexp : f.fir.exports[idx]? = some g)
    {table : List (FunId × Nat)} {D : Nat}
    (hTab : IxCC.Fir.checkDepthTable f.fir table = true)
    (hLookup : IxCC.Fir.lookupDepth table g = some D)
    {cert : ShapeCert} {plan : BigNatPlan} {s : Generic.Source F} {aNm bNm : String}
    {slope slack maxDepth : Nat} {rBool : Rep} {dIn idxC b : Nat} {cIn : CtorInfo}
    {entry : IxCC.Lam.CtorInfo}
    (hD : D ≤ slack)
    (fc : Gadgets.FieldCompatible F) (hchk : checkBytesPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) f.fir cert plan g)
    (hlay : DigestWordsInLayout f.fir cert dIn cIn idxC entry b)
    (LBool : BoolOutLayout f.fir cert rBool)
    (hab : aNm ≠ bNm)
    (hbFresh : bNm ∉ (List.range 8).map fun i => s!"_bp_{"a"}_{i}")
    (hwf : WorldHasFn s.world (qualified (funName g)) [aNm, bNm]
      (bytesDigestWordsEqBody (F := F) LBool dIn (Lower.ctorNameOf idxC cIn.key)
        (dataIsPtr f.fir cert (scanFeatures f.fir) dIn) aNm bNm))
    (hParam : ∀ fd, f.fir.fun? g = some fd → funParamReps f.fir cert g fd = [.data dIn, .data dIn])
    (hRet : funRetRep f.fir cert g = rBool)
    (hSpec : ∀ (cA cB : CtorInfo) (nsA nsB : List Nat),
      cA.key = cIn.key → cB.key = cIn.key → nsA.length = 8 → nsB.length = 8 →
      (∀ x ∈ nsA, x < min b natLimit) → (∀ x ∈ nsB, x < min b natLimit) →
      FrontFirSrcRunEq f idx root
        [firDigestWordsNat cA nsA, firDigestWordsNat cB nsB]
        (LBool.firBool (decide (nsA = nsB)))) :
    CertifiedBindingEntry f.fir cert plan s slope slack maxDepth .bytesDigestWordsEq :=
  CertifiedBindingEntry.ofDigestWordsEq fc hchk hslots hlay LBool hab hbFresh hwf hParam hRet
    fun cA cB nsA nsB hA hB hlA hlB hbA hbB =>
      frontFir_hBody_of_checkDepthTable hf hsrc hexp hTab hLookup hD
        (hSpec cA cB nsA nsB hA hB hlA hlB hbA hbB)

def clockedEntry_intNatAbs
    {cfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {f : IxCC.Recheck.FrontFir} (hf : IxCC.Recheck.runFir cfg Psrc c = .ok f)
    {idx : Nat} {addr : IxCC.Ixon.Address} {root : IxCC.Src.CId} {g : FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root)) (hexp : f.fir.exports[idx]? = some g)
    {table : List (FunId × Nat)} {D : Nat}
    (hTab : IxCC.Fir.checkDepthTable f.fir table = true)
    (hLookup : IxCC.Fir.lookupDepth table g = some D)
    {cert : ShapeCert} {plan : BigNatPlan} {s : Generic.Source F} {aNm : String}
    {slope slack maxDepth : Nat} {rInt rOut : BigRep}
    (hD : D ≤ slack)
    (fc : Gadgets.FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (iA : SignedNatBigAdapter (F := F) f.fir cert plan s.world rInt)
    (lOut : LimbsBigOutAdapter (F := F) f.fir cert plan s.world rOut)
    (hwf : WorldHasFn s.world (qualified (funName g)) [aNm]
      (iA.unwrapWrap aNm (lOut.wrapExpr (.call "KernelPrim::int_nat_abs" (some []) [iA.argExpr aNm]))))
    (hParam : ∀ fd, f.fir.fun? g = some fd → paramBigReps cert plan (bigFast f.fir cert) g fd = [rInt])
    (hRet : retBigRep cert plan (bigFast f.fir cert) g = rOut)
    (hSpec : ∀ vA a, iA.firSignedNat vA a →
      FrontFirSrcRunEq f idx root [vA] (.lit (.nat (Ix.Kernel.primIntNatAbs a)))) :
    CertifiedBindingEntry f.fir cert plan s slope slack maxDepth .primIntNatAbs :=
  CertifiedBindingEntry.ofIntNatAbs fc hchk iA lOut hwf hParam hRet
    fun vA a hA => frontFir_hBody_of_checkDepthTable hf hsrc hexp hTab hLookup hD (hSpec vA a hA)

def clockedEntry_intNeg
    {cfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {f : IxCC.Recheck.FrontFir} (hf : IxCC.Recheck.runFir cfg Psrc c = .ok f)
    {idx : Nat} {addr : IxCC.Ixon.Address} {root : IxCC.Src.CId} {g : FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root)) (hexp : f.fir.exports[idx]? = some g)
    {table : List (FunId × Nat)} {D : Nat}
    (hTab : IxCC.Fir.checkDepthTable f.fir table = true)
    (hLookup : IxCC.Fir.lookupDepth table g = some D)
    {cert : ShapeCert} {plan : BigNatPlan} {s : Generic.Source F} {aNm : String}
    {slope slack maxDepth : Nat} {rInt : BigRep}
    (hD : D ≤ slack)
    (fc : Gadgets.FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (iA : SignedNatBigAdapter (F := F) f.fir cert plan s.world rInt)
    (hwf : WorldHasFn s.world (qualified (funName g)) [aNm]
      (iA.unwrapWrap aNm (iA.wrapResultExpr (.call "KernelPrim::int_neg" (some []) [iA.argExpr aNm]))))
    (hParam : ∀ fd, f.fir.fun? g = some fd → paramBigReps cert plan (bigFast f.fir cert) g fd = [rInt])
    (hRet : retBigRep cert plan (bigFast f.fir cert) g = rInt)
    (hSpec : ∀ vA a, iA.firSignedNat vA a →
      FrontFirSrcRunEq f idx root [vA] (iA.firOut (Ix.Kernel.primIntNeg a))) :
    CertifiedBindingEntry f.fir cert plan s slope slack maxDepth .primIntNeg :=
  CertifiedBindingEntry.ofIntNeg fc hchk iA hwf hParam hRet
    fun vA a hA => frontFir_hBody_of_checkDepthTable hf hsrc hexp hTab hLookup hD (hSpec vA a hA)

def clockedEntry_intAdd
    {cfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {f : IxCC.Recheck.FrontFir} (hf : IxCC.Recheck.runFir cfg Psrc c = .ok f)
    {idx : Nat} {addr : IxCC.Ixon.Address} {root : IxCC.Src.CId} {g : FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root)) (hexp : f.fir.exports[idx]? = some g)
    {table : List (FunId × Nat)} {D : Nat}
    (hTab : IxCC.Fir.checkDepthTable f.fir table = true)
    (hLookup : IxCC.Fir.lookupDepth table g = some D)
    {cert : ShapeCert} {plan : BigNatPlan} {s : Generic.Source F} {aNm bNm : String}
    {slope slack maxDepth : Nat} {rInt : BigRep}
    (hD : D ≤ slack)
    (fc : Gadgets.FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (iA : SignedNatBigAdapter (F := F) f.fir cert plan s.world rInt)
    (hab : aNm ≠ bNm) (hFreshB : bNm ∉ iA.boundNames aNm)
    (hDisjAB : ∀ x ∈ iA.boundNames aNm, x ∉ iA.boundNames bNm)
    (hFreshA : aNm ∉ iA.boundNames bNm)
    (hwf : WorldHasFn s.world (qualified (funName g)) [aNm, bNm]
      (iA.unwrapWrap aNm (iA.unwrapWrap bNm
        (iA.wrapResultExpr (.call "KernelPrim::int_add" (some []) [iA.argExpr aNm, iA.argExpr bNm])))))
    (hParam : ∀ fd, f.fir.fun? g = some fd → paramBigReps cert plan (bigFast f.fir cert) g fd = [rInt, rInt])
    (hRet : retBigRep cert plan (bigFast f.fir cert) g = rInt)
    (hSpec : ∀ vA vB a b, iA.firSignedNat vA a → iA.firSignedNat vB b →
      FrontFirSrcRunEq f idx root [vA, vB] (iA.firOut (Ix.Kernel.primIntAdd a b))) :
    CertifiedBindingEntry f.fir cert plan s slope slack maxDepth .primIntAdd :=
  CertifiedBindingEntry.ofIntAdd fc hchk iA hab hFreshB hDisjAB hFreshA hwf hParam hRet
    fun vA vB a b hA hB => frontFir_hBody_of_checkDepthTable hf hsrc hexp hTab hLookup hD (hSpec vA vB a b hA hB)

def clockedEntry_intSub
    {cfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {f : IxCC.Recheck.FrontFir} (hf : IxCC.Recheck.runFir cfg Psrc c = .ok f)
    {idx : Nat} {addr : IxCC.Ixon.Address} {root : IxCC.Src.CId} {g : FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root)) (hexp : f.fir.exports[idx]? = some g)
    {table : List (FunId × Nat)} {D : Nat}
    (hTab : IxCC.Fir.checkDepthTable f.fir table = true)
    (hLookup : IxCC.Fir.lookupDepth table g = some D)
    {cert : ShapeCert} {plan : BigNatPlan} {s : Generic.Source F} {aNm bNm : String}
    {slope slack maxDepth : Nat} {rInt : BigRep}
    (hD : D ≤ slack)
    (fc : Gadgets.FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (iA : SignedNatBigAdapter (F := F) f.fir cert plan s.world rInt)
    (hab : aNm ≠ bNm) (hFreshB : bNm ∉ iA.boundNames aNm)
    (hDisjAB : ∀ x ∈ iA.boundNames aNm, x ∉ iA.boundNames bNm)
    (hFreshA : aNm ∉ iA.boundNames bNm)
    (hwf : WorldHasFn s.world (qualified (funName g)) [aNm, bNm]
      (iA.unwrapWrap aNm (iA.unwrapWrap bNm
        (iA.wrapResultExpr (.call "KernelPrim::int_sub" (some []) [iA.argExpr aNm, iA.argExpr bNm])))))
    (hParam : ∀ fd, f.fir.fun? g = some fd → paramBigReps cert plan (bigFast f.fir cert) g fd = [rInt, rInt])
    (hRet : retBigRep cert plan (bigFast f.fir cert) g = rInt)
    (hSpec : ∀ vA vB a b, iA.firSignedNat vA a → iA.firSignedNat vB b →
      FrontFirSrcRunEq f idx root [vA, vB] (iA.firOut (Ix.Kernel.primIntSub a b))) :
    CertifiedBindingEntry f.fir cert plan s slope slack maxDepth .primIntSub :=
  CertifiedBindingEntry.ofIntSub fc hchk iA hab hFreshB hDisjAB hFreshA hwf hParam hRet
    fun vA vB a b hA hB => frontFir_hBody_of_checkDepthTable hf hsrc hexp hTab hLookup hD (hSpec vA vB a b hA hB)

def clockedEntry_intMul
    {cfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {f : IxCC.Recheck.FrontFir} (hf : IxCC.Recheck.runFir cfg Psrc c = .ok f)
    {idx : Nat} {addr : IxCC.Ixon.Address} {root : IxCC.Src.CId} {g : FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root)) (hexp : f.fir.exports[idx]? = some g)
    {table : List (FunId × Nat)} {D : Nat}
    (hTab : IxCC.Fir.checkDepthTable f.fir table = true)
    (hLookup : IxCC.Fir.lookupDepth table g = some D)
    {cert : ShapeCert} {plan : BigNatPlan} {s : Generic.Source F} {aNm bNm : String}
    {slope slack maxDepth : Nat} {rInt : BigRep}
    (hD : D ≤ slack)
    (fc : Gadgets.FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (iA : SignedNatBigAdapter (F := F) f.fir cert plan s.world rInt)
    (hab : aNm ≠ bNm) (hFreshB : bNm ∉ iA.boundNames aNm)
    (hDisjAB : ∀ x ∈ iA.boundNames aNm, x ∉ iA.boundNames bNm)
    (hFreshA : aNm ∉ iA.boundNames bNm)
    (hwf : WorldHasFn s.world (qualified (funName g)) [aNm, bNm]
      (iA.unwrapWrap aNm (iA.unwrapWrap bNm
        (iA.wrapResultExpr (.call "KernelPrim::int_mul" (some []) [iA.argExpr aNm, iA.argExpr bNm])))))
    (hParam : ∀ fd, f.fir.fun? g = some fd → paramBigReps cert plan (bigFast f.fir cert) g fd = [rInt, rInt])
    (hRet : retBigRep cert plan (bigFast f.fir cert) g = rInt)
    (hSpec : ∀ vA vB a b, iA.firSignedNat vA a → iA.firSignedNat vB b →
      FrontFirSrcRunEq f idx root [vA, vB] (iA.firOut (Ix.Kernel.primIntMul a b))) :
    CertifiedBindingEntry f.fir cert plan s slope slack maxDepth .primIntMul :=
  CertifiedBindingEntry.ofIntMul fc hchk iA hab hFreshB hDisjAB hFreshA hwf hParam hRet
    fun vA vB a b hA hB => frontFir_hBody_of_checkDepthTable hf hsrc hexp hTab hLookup hD (hSpec vA vB a b hA hB)

def clockedEntry_intEdiv
    {cfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {f : IxCC.Recheck.FrontFir} (hf : IxCC.Recheck.runFir cfg Psrc c = .ok f)
    {idx : Nat} {addr : IxCC.Ixon.Address} {root : IxCC.Src.CId} {g : FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root)) (hexp : f.fir.exports[idx]? = some g)
    {table : List (FunId × Nat)} {D : Nat}
    (hTab : IxCC.Fir.checkDepthTable f.fir table = true)
    (hLookup : IxCC.Fir.lookupDepth table g = some D)
    {cert : ShapeCert} {plan : BigNatPlan} {s : Generic.Source F} {aNm bNm : String}
    {slope slack maxDepth : Nat} {rInt : BigRep}
    (hD : D ≤ slack)
    (fc : Gadgets.FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (iA : SignedNatBigAdapter (F := F) f.fir cert plan s.world rInt)
    (hab : aNm ≠ bNm) (hFreshB : bNm ∉ iA.boundNames aNm)
    (hDisjAB : ∀ x ∈ iA.boundNames aNm, x ∉ iA.boundNames bNm)
    (hFreshA : aNm ∉ iA.boundNames bNm)
    (hwf : WorldHasFn s.world (qualified (funName g)) [aNm, bNm]
      (iA.unwrapWrap aNm (iA.unwrapWrap bNm
        (iA.wrapResultExpr (.call "KernelPrim::int_ediv" (some []) [iA.argExpr aNm, iA.argExpr bNm])))))
    (hParam : ∀ fd, f.fir.fun? g = some fd → paramBigReps cert plan (bigFast f.fir cert) g fd = [rInt, rInt])
    (hRet : retBigRep cert plan (bigFast f.fir cert) g = rInt)
    (hSpec : ∀ vA vB a b, iA.firSignedNat vA a → iA.firSignedNat vB b →
      FrontFirSrcRunEq f idx root [vA, vB] (iA.firOut (Ix.Kernel.primIntEdiv a b))) :
    CertifiedBindingEntry f.fir cert plan s slope slack maxDepth .primIntEdiv :=
  CertifiedBindingEntry.ofIntEdiv fc hchk iA hab hFreshB hDisjAB hFreshA hwf hParam hRet
    fun vA vB a b hA hB => frontFir_hBody_of_checkDepthTable hf hsrc hexp hTab hLookup hD (hSpec vA vB a b hA hB)

def clockedEntry_intEmod
    {cfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {f : IxCC.Recheck.FrontFir} (hf : IxCC.Recheck.runFir cfg Psrc c = .ok f)
    {idx : Nat} {addr : IxCC.Ixon.Address} {root : IxCC.Src.CId} {g : FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root)) (hexp : f.fir.exports[idx]? = some g)
    {table : List (FunId × Nat)} {D : Nat}
    (hTab : IxCC.Fir.checkDepthTable f.fir table = true)
    (hLookup : IxCC.Fir.lookupDepth table g = some D)
    {cert : ShapeCert} {plan : BigNatPlan} {s : Generic.Source F} {aNm bNm : String}
    {slope slack maxDepth : Nat} {rInt : BigRep}
    (hD : D ≤ slack)
    (fc : Gadgets.FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (iA : SignedNatBigAdapter (F := F) f.fir cert plan s.world rInt)
    (hab : aNm ≠ bNm) (hFreshB : bNm ∉ iA.boundNames aNm)
    (hDisjAB : ∀ x ∈ iA.boundNames aNm, x ∉ iA.boundNames bNm)
    (hFreshA : aNm ∉ iA.boundNames bNm)
    (hwf : WorldHasFn s.world (qualified (funName g)) [aNm, bNm]
      (iA.unwrapWrap aNm (iA.unwrapWrap bNm
        (iA.wrapResultExpr (.call "KernelPrim::int_emod" (some []) [iA.argExpr aNm, iA.argExpr bNm])))))
    (hParam : ∀ fd, f.fir.fun? g = some fd → paramBigReps cert plan (bigFast f.fir cert) g fd = [rInt, rInt])
    (hRet : retBigRep cert plan (bigFast f.fir cert) g = rInt)
    (hSpec : ∀ vA vB a b, iA.firSignedNat vA a → iA.firSignedNat vB b →
      FrontFirSrcRunEq f idx root [vA, vB] (iA.firOut (Ix.Kernel.primIntEmod a b))) :
    CertifiedBindingEntry f.fir cert plan s slope slack maxDepth .primIntEmod :=
  CertifiedBindingEntry.ofIntEmod fc hchk iA hab hFreshB hDisjAB hFreshA hwf hParam hRet
    fun vA vB a b hA hB => frontFir_hBody_of_checkDepthTable hf hsrc hexp hTab hLookup hD (hSpec vA vB a b hA hB)

def clockedEntry_intBdiv
    {cfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {f : IxCC.Recheck.FrontFir} (hf : IxCC.Recheck.runFir cfg Psrc c = .ok f)
    {idx : Nat} {addr : IxCC.Ixon.Address} {root : IxCC.Src.CId} {g : FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root)) (hexp : f.fir.exports[idx]? = some g)
    {table : List (FunId × Nat)} {D : Nat}
    (hTab : IxCC.Fir.checkDepthTable f.fir table = true)
    (hLookup : IxCC.Fir.lookupDepth table g = some D)
    {cert : ShapeCert} {plan : BigNatPlan} {s : Generic.Source F} {aNm mNm : String}
    {slope slack maxDepth : Nat} {rInt rLimb : BigRep}
    (hD : D ≤ slack)
    (fc : Gadgets.FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (iA : SignedNatBigAdapter (F := F) f.fir cert plan s.world rInt)
    (lIn : LimbsBigInAdapter (F := F) f.fir cert plan s.world rLimb)
    (ham : aNm ≠ mNm) (hFreshM : mNm ∉ iA.boundNames aNm)
    (hwf : WorldHasFn s.world (qualified (funName g)) [aNm, mNm]
      (iA.unwrapWrap aNm (iA.wrapResultExpr (.call "KernelPrim::int_bdiv" (some []) [iA.argExpr aNm, lIn.unwrapExpr mNm]))))
    (hParam : ∀ fd, f.fir.fun? g = some fd → paramBigReps cert plan (bigFast f.fir cert) g fd = [rInt, rLimb])
    (hRet : retBigRep cert plan (bigFast f.fir cert) g = rInt)
    (hSpec : ∀ vA a m, iA.firSignedNat vA a →
      FrontFirSrcRunEq f idx root [vA, .lit (.nat m)] (iA.firOut (Ix.Kernel.primIntBdiv a m))) :
    CertifiedBindingEntry f.fir cert plan s slope slack maxDepth .primIntBdiv :=
  CertifiedBindingEntry.ofIntBdiv fc hchk iA lIn ham hFreshM hwf hParam hRet
    fun vA a m hA => frontFir_hBody_of_checkDepthTable hf hsrc hexp hTab hLookup hD (hSpec vA a m hA)

def clockedEntry_intBmod
    {cfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {f : IxCC.Recheck.FrontFir} (hf : IxCC.Recheck.runFir cfg Psrc c = .ok f)
    {idx : Nat} {addr : IxCC.Ixon.Address} {root : IxCC.Src.CId} {g : FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root)) (hexp : f.fir.exports[idx]? = some g)
    {table : List (FunId × Nat)} {D : Nat}
    (hTab : IxCC.Fir.checkDepthTable f.fir table = true)
    (hLookup : IxCC.Fir.lookupDepth table g = some D)
    {cert : ShapeCert} {plan : BigNatPlan} {s : Generic.Source F} {aNm mNm : String}
    {slope slack maxDepth : Nat} {rInt rLimb : BigRep}
    (hD : D ≤ slack)
    (fc : Gadgets.FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (iA : SignedNatBigAdapter (F := F) f.fir cert plan s.world rInt)
    (lIn : LimbsBigInAdapter (F := F) f.fir cert plan s.world rLimb)
    (ham : aNm ≠ mNm) (hFreshM : mNm ∉ iA.boundNames aNm)
    (hwf : WorldHasFn s.world (qualified (funName g)) [aNm, mNm]
      (iA.unwrapWrap aNm (iA.wrapResultExpr (.call "KernelPrim::int_bmod" (some []) [iA.argExpr aNm, lIn.unwrapExpr mNm]))))
    (hParam : ∀ fd, f.fir.fun? g = some fd → paramBigReps cert plan (bigFast f.fir cert) g fd = [rInt, rLimb])
    (hRet : retBigRep cert plan (bigFast f.fir cert) g = rInt)
    (hSpec : ∀ vA a m, iA.firSignedNat vA a →
      FrontFirSrcRunEq f idx root [vA, .lit (.nat m)] (iA.firOut (Ix.Kernel.primIntBmod a m))) :
    CertifiedBindingEntry f.fir cert plan s slope slack maxDepth .primIntBmod :=
  CertifiedBindingEntry.ofIntBmod fc hchk iA lIn ham hFreshM hwf hParam hRet
    fun vA a m hA => frontFir_hBody_of_checkDepthTable hf hsrc hexp hTab hLookup hD (hSpec vA a m hA)

def clockedEntry_intPow
    {cfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {f : IxCC.Recheck.FrontFir} (hf : IxCC.Recheck.runFir cfg Psrc c = .ok f)
    {idx : Nat} {addr : IxCC.Ixon.Address} {root : IxCC.Src.CId} {g : FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root)) (hexp : f.fir.exports[idx]? = some g)
    {table : List (FunId × Nat)} {D : Nat}
    (hTab : IxCC.Fir.checkDepthTable f.fir table = true)
    (hLookup : IxCC.Fir.lookupDepth table g = some D)
    {cert : ShapeCert} {plan : BigNatPlan} {s : Generic.Source F} {aNm eNm : String}
    {slope slack maxDepth : Nat} {rInt rLimb : BigRep}
    (hD : D ≤ slack)
    (fc : Gadgets.FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (iA : SignedNatBigAdapter (F := F) f.fir cert plan s.world rInt)
    (lIn : LimbsBigInAdapter (F := F) f.fir cert plan s.world rLimb)
    (hae : aNm ≠ eNm) (hFreshE : eNm ∉ iA.boundNames aNm)
    (hwf : WorldHasFn s.world (qualified (funName g)) [aNm, eNm]
      (iA.unwrapWrap aNm (iA.wrapResultExpr (.call "KernelPrim::int_pow" (some []) [iA.argExpr aNm, lIn.unwrapExpr eNm]))))
    (hParam : ∀ fd, f.fir.fun? g = some fd → paramBigReps cert plan (bigFast f.fir cert) g fd = [rInt, rLimb])
    (hRet : retBigRep cert plan (bigFast f.fir cert) g = rInt)
    (hSpec : ∀ vA a e, iA.firSignedNat vA a →
      FrontFirSrcRunEq f idx root [vA, .lit (.nat e)] (iA.firOut (Ix.Kernel.primIntPow a e))) :
    CertifiedBindingEntry f.fir cert plan s slope slack maxDepth .primIntPow :=
  CertifiedBindingEntry.ofIntPow fc hchk iA lIn hae hFreshE hwf hParam hRet
    fun vA a e hA => frontFir_hBody_of_checkDepthTable hf hsrc hexp hTab hLookup hD (hSpec vA a e hA)

def clockedEntry_strUtf8Encode
    {cfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {f : IxCC.Recheck.FrontFir} (hf : IxCC.Recheck.runFir cfg Psrc c = .ok f)
    {idx : Nat} {addr : IxCC.Ixon.Address} {root : IxCC.Src.CId} {g : FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root)) (hexp : f.fir.exports[idx]? = some g)
    {table : List (FunId × Nat)} {D : Nat}
    (hTab : IxCC.Fir.checkDepthTable f.fir table = true)
    (hLookup : IxCC.Fir.lookupDepth table g = some D)
    {cert : ShapeCert} {plan : BigNatPlan} {s : Generic.Source F} {cpNm tlNm : String}
    {slope slack maxDepth : Nat} {rCh rStream : BigRep}
    (hD : D ≤ slack)
    (fc : Gadgets.FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (cA : CharBigInAdapter (F := F) f.fir cert plan s.world rCh)
    (sA : ByteStreamBigAdapter (F := F) f.fir cert plan s.world rStream)
    (hct : cpNm ≠ tlNm)
    (hwf : WorldHasFn s.world (qualified (funName g)) [cpNm, tlNm]
      (sA.wrapExpr (.call "KernelPrim::utf8_encode_prepend" (some []) [cA.unwrapExpr cpNm, sA.unwrapExpr tlNm])))
    (hParam : ∀ fd, f.fir.fun? g = some fd → paramBigReps cert plan (bigFast f.fir cert) g fd = [rCh, rStream])
    (hRet : retBigRep cert plan (bigFast f.fir cert) g = rStream)
    (hSpec : ∀ vCh vTl (ch : Char) bs, cA.firChar vCh ch → sA.firBytes vTl bs →
      FrontFirSrcRunEq f idx root [vCh, vTl] (sA.firOut (Ix.Kernel.primUtf8EncodePrepend ch.toNat bs))) :
    CertifiedBindingEntry f.fir cert plan s slope slack maxDepth .primStrUtf8Encode :=
  CertifiedBindingEntry.ofStrUtf8Encode fc hchk cA sA hct hwf hParam hRet
    fun vCh vTl ch bs hCh hTl =>
      frontFir_hBody_of_checkDepthTable hf hsrc hexp hTab hLookup hD (hSpec vCh vTl ch bs hCh hTl)

/-! #### 6.3b: All 4 Recursive `ixvm.prim.str_*` `CertifiedBindingEntry` Builders via `checkStructRecFun` & `FirCallBudget` (ZERO `hLamClk`/`hAnfClk`) -/

def clockedEntry_strByteSizeBigNat
    {cfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {f : IxCC.Recheck.FrontFir} (hf : IxCC.Recheck.runFir cfg Psrc c = .ok f)
    {idx : Nat} {addr : IxCC.Ixon.Address} {root : IxCC.Src.CId} {g : FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root)) (hexp : f.fir.exports[idx]? = some g)
    {table : List (FunId × Nat)} {cNil cCons : CtorInfo} {H : Nat}
    (hne : cNil.key ≠ cCons.key)
    (hTab : IxCC.Fir.checkDepthTable f.fir table = true)
    (hRec : IxCC.Fir.checkStructRecFun f.fir table g 0 cCons.key 1 H = true)
    {cert : ShapeCert} {plan : BigNatPlan} {s : Generic.Source F} {aNm : String}
    {slope slack maxDepth : Nat} {rStream : BigRep}
    (hH : H ≤ slack) (hMax : maxDepth ≤ natLimit)
    (fc : Gadgets.FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (sA : ByteStreamBigAdapter (F := F) f.fir cert plan s.world rStream)
    (hsA : FirByteStreamAdapterMatches sA cNil cCons)
    (hwf : WorldHasFn s.world (qualified (funName g)) [aNm]
      (.call "KernelPrim::klimbs_of_field" (some [])
        [.call "KernelPrim::bytestream_len" (some []) [sA.unwrapExpr aNm]]))
    (hParam : ∀ fd, f.fir.fun? g = some fd → paramBigReps cert plan (bigFast f.fir cert) g fd = [rStream])
    (hRet : retBigRep cert plan (bigFast f.fir cert) g = .bigNat)
    (hSpec : ∀ vA sa, sA.firBytes vA sa →
      FrontFirSrcRunEq f idx root [vA] (.lit (.nat (Ix.Kernel.primBytesLen sa)))) :
    CertifiedBindingEntry f.fir cert plan s slope slack maxDepth .primStrByteSize :=
  CertifiedBindingEntry.ofStrByteSizeBigNat hMax fc hchk sA hwf hParam hRet
    fun d' vA sa hsa hlen =>
      frontFir_hBody_of_checkStructRecFun hf hsrc hexp hTab hRec (hSpec vA sa hsa) (by
        have hM : IxCC.Fir.valMeasure f.fir.known cCons.key 1 ([vA].getD 0 .erased) = sa.length := by
          dsimp only [List.getD, List.getElem?_cons_zero, Option.getD_some]
          rw [hsA.1 vA sa hsa]
          exact valMeasure_firByteList f.fir.known hne sa
        rw [hM]
        have h1 : d' + 1 ≤ (slope + 1) * (d' + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos slope)
        omega)

def clockedEntry_strByteSizeField
    {cfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {f : IxCC.Recheck.FrontFir} (hf : IxCC.Recheck.runFir cfg Psrc c = .ok f)
    {idx : Nat} {addr : IxCC.Ixon.Address} {root : IxCC.Src.CId} {g : FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root)) (hexp : f.fir.exports[idx]? = some g)
    {table : List (FunId × Nat)} {cNil cCons : CtorInfo} {H : Nat}
    (hne : cNil.key ≠ cCons.key)
    (hTab : IxCC.Fir.checkDepthTable f.fir table = true)
    (hRec : IxCC.Fir.checkStructRecFun f.fir table g 0 cCons.key 1 H = true)
    {cert : ShapeCert} {plan : BigNatPlan} {s : Generic.Source F} {aNm : String}
    {slope slack maxDepth bOut : Nat} {rStream : BigRep}
    (hH : H ≤ slack) (hMax : maxDepth ≤ min bOut natLimit)
    (fc : Gadgets.FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (sA : ByteStreamBigAdapter (F := F) f.fir cert plan s.world rStream)
    (hsA : FirByteStreamAdapterMatches sA cNil cCons)
    (hwf : WorldHasFn s.world (qualified (funName g)) [aNm]
      (.call "KernelPrim::bytestream_len" (some []) [sA.unwrapExpr aNm]))
    (hParam : ∀ fd, f.fir.fun? g = some fd → paramBigReps cert plan (bigFast f.fir cert) g fd = [rStream])
    (hRet : retBigRep cert plan (bigFast f.fir cert) g = .base (.nat bOut))
    (hSpec : ∀ vA sa, sA.firBytes vA sa →
      FrontFirSrcRunEq f idx root [vA] (.lit (.nat (Ix.Kernel.primBytesLen sa)))) :
    CertifiedBindingEntry f.fir cert plan s slope slack maxDepth .primStrByteSize :=
  CertifiedBindingEntry.ofStrByteSizeField hMax fc hchk sA hwf hParam hRet
    fun d' vA sa hsa hlen =>
      frontFir_hBody_of_checkStructRecFun hf hsrc hexp hTab hRec (hSpec vA sa hsa) (by
        have hM : IxCC.Fir.valMeasure f.fir.known cCons.key 1 ([vA].getD 0 .erased) = sa.length := by
          dsimp only [List.getD, List.getElem?_cons_zero, Option.getD_some]
          rw [hsA.1 vA sa hsa]
          exact valMeasure_firByteList f.fir.known hne sa
        rw [hM]
        have h1 : d' + 1 ≤ (slope + 1) * (d' + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos slope)
        omega)

def clockedEntry_strAppend
    {cfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {f : IxCC.Recheck.FrontFir} (hf : IxCC.Recheck.runFir cfg Psrc c = .ok f)
    {idx : Nat} {addr : IxCC.Ixon.Address} {root : IxCC.Src.CId} {g : FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root)) (hexp : f.fir.exports[idx]? = some g)
    {table : List (FunId × Nat)} {cNil cCons : CtorInfo} {H : Nat}
    (hne : cNil.key ≠ cCons.key)
    (hTab : IxCC.Fir.checkDepthTable f.fir table = true)
    (hRec : IxCC.Fir.checkStructRecFun f.fir table g 0 cCons.key 1 H = true)
    {cert : ShapeCert} {plan : BigNatPlan} {s : Generic.Source F} {aNm bNm : String}
    {slope slack maxDepth : Nat} {rStream : BigRep}
    (hH : H ≤ slack)
    (fc : Gadgets.FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (sA : ByteStreamBigAdapter (F := F) f.fir cert plan s.world rStream)
    (hsA : FirByteStreamAdapterMatches sA cNil cCons)
    (hab : aNm ≠ bNm)
    (hwf : WorldHasFn s.world (qualified (funName g)) [aNm, bNm]
      (sA.wrapExpr (.call "KernelPrim::bytestream_concat" (some []) [sA.unwrapExpr aNm, sA.unwrapExpr bNm])))
    (hParam : ∀ fd, f.fir.fun? g = some fd → paramBigReps cert plan (bigFast f.fir cert) g fd = [rStream, rStream])
    (hRet : retBigRep cert plan (bigFast f.fir cert) g = rStream)
    (hSpec : ∀ vA vB sa sb, sA.firBytes vA sa → sA.firBytes vB sb →
      FrontFirSrcRunEq f idx root [vA, vB] (sA.firOut (Ix.Kernel.primBytesAppend sa sb))) :
    CertifiedBindingEntry f.fir cert plan s slope slack maxDepth .primStrAppend :=
  CertifiedBindingEntry.ofStrAppend fc hchk sA hab hwf hParam hRet
    fun d' vA vB sa sb hsa hsb hlen =>
      frontFir_hBody_of_checkStructRecFun hf hsrc hexp hTab hRec (hSpec vA vB sa sb hsa hsb) (by
        have hM : IxCC.Fir.valMeasure f.fir.known cCons.key 1 ([vA, vB].getD 0 .erased) = sa.length := by
          dsimp only [List.getD, List.getElem?_cons_zero, Option.getD_some]
          rw [hsA.1 vA sa hsa]
          exact valMeasure_firByteList f.fir.known hne sa
        rw [hM]
        have h1 : d' + 1 ≤ (slope + 1) * (d' + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos slope)
        omega)

def clockedEntry_strEq
    {cfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {f : IxCC.Recheck.FrontFir} (hf : IxCC.Recheck.runFir cfg Psrc c = .ok f)
    {idx : Nat} {addr : IxCC.Ixon.Address} {root : IxCC.Src.CId} {g : FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root)) (hexp : f.fir.exports[idx]? = some g)
    {B : FunId → List Val → Nat} (hB : IxCC.Fir.FirCallBudget f.fir B)
    {cert : ShapeCert} {plan : BigNatPlan} {s : Generic.Source F} {aNm bNm : String}
    {slope slack maxDepth : Nat} {rStream rOut : BigRep}
    (fc : Gadgets.FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (sA : ByteStreamBigAdapter (F := F) f.fir cert plan s.world rStream)
    (bOut : BoolBigOutAdapter (F := F) f.fir cert plan s.world rOut)
    (hab : aNm ≠ bNm)
    (hwf : WorldHasFn s.world (qualified (funName g)) [aNm, bNm]
      (bOut.wrapExpr (.call "KernelPrim::bytestream_eq" (some []) [sA.unwrapExpr aNm, sA.unwrapExpr bNm])))
    (hParam : ∀ fd, f.fir.fun? g = some fd → paramBigReps cert plan (bigFast f.fir cert) g fd = [rStream, rStream])
    (hRet : retBigRep cert plan (bigFast f.fir cert) g = rOut)
    (hBudgetLe : ∀ d' vA vB sa sb, sA.firBytes vA sa → sA.firBytes vB sb →
      KernelPrimSpec.bytesCommonPrefixLen sa sb ≤ d' →
      B g [vA, vB] ≤ (slope + 1) * (d' + 1) + slack)
    (hSpec : ∀ vA vB sa sb, sA.firBytes vA sa → sA.firBytes vB sb →
      FrontFirSrcRunEq f idx root [vA, vB] (bOut.firBool (Ix.Kernel.primBytesEq sa sb))) :
    CertifiedBindingEntry f.fir cert plan s slope slack maxDepth .primStrEq :=
  CertifiedBindingEntry.ofStrEq fc hchk sA bOut hab hwf hParam hRet
    fun d' vA vB sa sb hsa hsb hpref =>
      frontFir_hBody_of_callBudget hf hsrc hexp hB (hSpec vA vB sa sb hsa hsb)
        (hBudgetLe d' vA vB sa sb hsa hsb hpref)

def clockedEntry_strLastChar
    {cfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {f : IxCC.Recheck.FrontFir} (hf : IxCC.Recheck.runFir cfg Psrc c = .ok f)
    {idx : Nat} {addr : IxCC.Ixon.Address} {root : IxCC.Src.CId} {g : FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root)) (hexp : f.fir.exports[idx]? = some g)
    {B : FunId → List Val → Nat} (hB : IxCC.Fir.FirCallBudget f.fir B)
    {cert : ShapeCert} {plan : BigNatPlan} {s : Generic.Source F} {aNm : String}
    {slope slack maxDepth bOut : Nat} {rStream : BigRep}
    (fc : Gadgets.FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (sA : ByteStreamBigAdapter (F := F) f.fir cert plan s.world rStream)
    (hbOut : 1114112 ≤ bOut)
    (hwf : WorldHasFn s.world (qualified (funName g)) [aNm]
      (.call "KernelPrim::utf8_last_codepoint" (some []) [sA.unwrapExpr aNm]))
    (hParam : ∀ fd, f.fir.fun? g = some fd → paramBigReps cert plan (bigFast f.fir cert) g fd = [rStream])
    (hRet : retBigRep cert plan (bigFast f.fir cert) g = .base (.nat bOut))
    (hBudgetLe : ∀ d' vA bs, sA.firBytes vA bs →
      (∃ cs : List Char, cs.flatMap String.utf8EncodeChar = bs ∧ cs.length ≤ d' ∧ bs.length ≤ 4 * d') →
      B g [vA] ≤ (slope + 1) * (d' + 1) + slack)
    (hSpec : ∀ vA bs, sA.firBytes vA bs →
      FrontFirSrcRunEq f idx root [vA] (.lit (.nat (Ix.Kernel.primUtf8LastChar bs)))) :
    CertifiedBindingEntry f.fir cert plan s slope slack maxDepth .primStrLastChar :=
  CertifiedBindingEntry.ofStrLastChar fc hchk sA hbOut hwf hParam hRet
    fun d' vA bs hbs hvalid =>
      frontFir_hBody_of_callBudget hf hsrc hexp hB (hSpec vA bs hbs) (hBudgetLe d' vA bs hbs hvalid)

def clockedEntry_strLastCharBigNat
    {cfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {f : IxCC.Recheck.FrontFir} (hf : IxCC.Recheck.runFir cfg Psrc c = .ok f)
    {idx : Nat} {addr : IxCC.Ixon.Address} {root : IxCC.Src.CId} {g : FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root)) (hexp : f.fir.exports[idx]? = some g)
    {B : FunId → List Val → Nat} (hB : IxCC.Fir.FirCallBudget f.fir B)
    {cert : ShapeCert} {plan : BigNatPlan} {s : Generic.Source F} {aNm : String}
    {slope slack maxDepth : Nat} {rStream : BigRep}
    (fc : Gadgets.FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (sA : ByteStreamBigAdapter (F := F) f.fir cert plan s.world rStream)
    (hwf : WorldHasFn s.world (qualified (funName g)) [aNm]
      (.call "KernelPrim::klimbs_of_field" (some [])
        [.call "KernelPrim::utf8_last_codepoint" (some []) [sA.unwrapExpr aNm]]))
    (hParam : ∀ fd, f.fir.fun? g = some fd → paramBigReps cert plan (bigFast f.fir cert) g fd = [rStream])
    (hRet : retBigRep cert plan (bigFast f.fir cert) g = .bigNat)
    (hBudgetLe : ∀ d' vA bs, sA.firBytes vA bs →
      (∃ cs : List Char, cs.flatMap String.utf8EncodeChar = bs ∧ cs.length ≤ d' ∧ bs.length ≤ 4 * d') →
      B g [vA] ≤ (slope + 1) * (d' + 1) + slack)
    (hSpec : ∀ vA bs, sA.firBytes vA bs →
      FrontFirSrcRunEq f idx root [vA] (.lit (.nat (Ix.Kernel.primUtf8LastChar bs)))) :
    CertifiedBindingEntry f.fir cert plan s slope slack maxDepth .primStrLastChar :=
  CertifiedBindingEntry.ofStrLastCharBigNat fc hchk sA hwf hParam hRet
    fun d' vA bs hbs hvalid =>
      frontFir_hBody_of_callBudget hf hsrc hexp hB (hSpec vA bs hbs) (hBudgetLe d' vA bs hbs hvalid)

/-! #### 6.3c: All 4 `Blake3Linear` `CertifiedBindingEntry` Builders via `FirCallBudget` (ZERO `hLamClk`/`hAnfClk`/`hTermAtDepth`!) -/

/-- **Zero-`hTermAtDepth` / Zero-`hLamClk` / Zero-`hAnfClk` `CertifiedBindingEntry` for `blake3.hash`:**
discharges `hBody` directly from `Recheck.runFir` + `Src.run` + `FirCallBudget f.fir B`
via `ClockedFrontBounds.front_fir_forward_of_budget_eq`. -/
def clockedEntry_blake3Hash_of_callBudget
    {cfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {f : IxCC.Recheck.FrontFir} (hf : IxCC.Recheck.runFir cfg Psrc c = .ok f)
    {idx : Nat} {addr : IxCC.Ixon.Address} {root : IxCC.Src.CId} {g : FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root)) (hexp : f.fir.exports[idx]? = some g)
    {B : FunId → List Val → Nat} (hB : IxCC.Fir.FirCallBudget f.fir B)
    {cert : ShapeCert} {plan : BigNatPlan} {s : Generic.Source F} {argNm : String}
    {linSlope linSlack slope slack maxDepth : Nat} {rIn : Rep} {dOut idxNil idxCons : Nat}
    {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (hSlope : linSlope ≤ slope) (hSlack : linSlack ≤ slack) (hMax : maxDepth ≤ natLimit)
    (fc : TypedGadgets.FieldCompatible64 F) (hchk : checkBlake3World s = true)
    (hslots : BigSlotBridge (F := F) f.fir cert plan g)
    (sIn : StreamInBridge f.fir cert s.world rIn)
    (LOut : DataByteListLayout f.fir cert dOut cNil cCons idxNil idxCons eNil eCons)
    (hwf : WorldHasFn s.world (qualified (funName g)) [argNm]
      (.letValue (.bind "_b3_fs")
        (.call "Blake3::address_to_fields" (some [])
          [.call "Blake3::digest_bytes" (some [])
            [.call "Blake3::hash" (some []) [sIn.unwrapExpr argNm]]])
        (qualifyExprF F (WitnessIO.fields32ToDataByteListExpr LOut.toWitnessDesc "_b3_fs"))))
    (hParam : ∀ fd, f.fir.fun? g = some fd → funParamReps f.fir cert g fd = [rIn])
    (hRet : funRetRep f.fir cert g = .data dOut)
    (hBudgetLe : ∀ d' v0 bytes, sIn.firBytes v0 bytes → bytes.length ≤ 64 * (d' + 1) → d' < maxDepth →
      B g [v0] ≤ (linSlope + 1) * (d' + 1) + linSlack)
    (hSpec : ∀ v0 bytes, sIn.firBytes v0 bytes →
      FrontFirSrcRunEq f idx root [v0] (firByteList cNil cCons (Blake3.Pure.digest bytes).toList)) :
    CertifiedBindingEntry f.fir cert plan s slope slack maxDepth .blake3Hash :=
  CertifiedBindingEntry.ofBlake3HashCertifiedLinear hSlope hSlack hMax fc hchk hslots sIn LOut
    hwf hParam hRet fun d' v0 bytes hfb hlen hlt =>
      frontFir_hBody_of_callBudget hf hsrc hexp hB (hSpec v0 bytes hfb)
        (hBudgetLe d' v0 bytes hfb hlen hlt)

/-- **`Blake3Linear`-specialized `blake3.hash` builder (ZERO `hTermAtDepth`/`hLamClk`/`hAnfClk`):**
automatically discharges `k ≤ (0 + 1) * (d' + 1) + 137` via `Blake3Linear.blake3LinearByteList_firDepth_below_natLimit`. -/
def clockedEntry_blake3Hash_of_blake3LinearBudget
    {cfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {f : IxCC.Recheck.FrontFir} (hf : IxCC.Recheck.runFir cfg Psrc c = .ok f)
    {idx : Nat} {addr : IxCC.Ixon.Address} {root : IxCC.Src.CId} {g : FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root)) (hexp : f.fir.exports[idx]? = some g)
    {B : FunId → List Val → Nat} (hB : IxCC.Fir.FirCallBudget f.fir B)
    {cert : ShapeCert} {plan : BigNatPlan} {s : Generic.Source F} {argNm : String}
    {slope slack maxDepth : Nat} {rIn : Rep} {dOut idxNil idxCons : Nat}
    {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (hSlack : 137 ≤ slack) (hMax : maxDepth ≤ natLimit)
    (fc : TypedGadgets.FieldCompatible64 F) (hchk : checkBlake3World s = true)
    (hslots : BigSlotBridge (F := F) f.fir cert plan g)
    (sIn : StreamInBridge f.fir cert s.world rIn)
    (LOut : DataByteListLayout f.fir cert dOut cNil cCons idxNil idxCons eNil eCons)
    (hwf : WorldHasFn s.world (qualified (funName g)) [argNm]
      (.letValue (.bind "_b3_fs")
        (.call "Blake3::address_to_fields" (some [])
          [.call "Blake3::digest_bytes" (some [])
            [.call "Blake3::hash" (some []) [sIn.unwrapExpr argNm]]])
        (qualifyExprF F (WitnessIO.fields32ToDataByteListExpr LOut.toWitnessDesc "_b3_fs"))))
    (hParam : ∀ fd, f.fir.fun? g = some fd → funParamReps f.fir cert g fd = [rIn])
    (hRet : funRetRep f.fir cert g = .data dOut)
    (hBudgetLe : ∀ v0 bytes, sIn.firBytes v0 bytes →
      B g [v0] ≤ IxCCAiur.IxVM.Blake3Linear.blake3LinearByteListFirDepth
        (IxCCAiur.IxVM.Wire.byteListOfUInt8List bytes))
    (hSpec : ∀ v0 bytes, sIn.firBytes v0 bytes →
      FrontFirSrcRunEq f idx root [v0] (firByteList cNil cCons (Blake3.Pure.digest bytes).toList)) :
    CertifiedBindingEntry f.fir cert plan s slope slack maxDepth .blake3Hash :=
  CertifiedBindingEntry.ofBlake3HashFromBlake3Linear hSlack hMax fc hchk hslots sIn LOut
    hwf hParam hRet fun v0 bytes hfb => by
      rw [IxCCAiur.IxVM.Blake3Linear.blake3LinearByteList_eq_digest,
          byteListToUInt8List_ofUInt8List_local]
      exact frontFir_run_at_callBudget hf hsrc hexp hB (hSpec v0 bytes hfb) (hBudgetLe v0 bytes hfb)

/-- **Zero-`hTermAtDepth` / Zero-`hLamClk` / Zero-`hAnfClk` `CertifiedBindingEntry` for `blake3.hash_words`:** -/
def clockedEntry_blake3HashWords_of_callBudget
    {cfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {f : IxCC.Recheck.FrontFir} (hf : IxCC.Recheck.runFir cfg Psrc c = .ok f)
    {idx : Nat} {addr : IxCC.Ixon.Address} {root : IxCC.Src.CId} {g : FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root)) (hexp : f.fir.exports[idx]? = some g)
    {B : FunId → List Val → Nat} (hB : IxCC.Fir.FirCallBudget f.fir B)
    {cert : ShapeCert} {plan : BigNatPlan} {s : Generic.Source F} {argNm : String}
    {linSlope linSlack slope slack maxDepth : Nat} {rIn : Rep} {dOut idxC b : Nat}
    {cOut : CtorInfo} {entry : IxCC.Lam.CtorInfo}
    (hSlope : linSlope ≤ slope) (hSlack : linSlack ≤ slack) (hMax : maxDepth ≤ natLimit)
    (fc : TypedGadgets.FieldCompatible64 F) (hchk : checkBlake3World s = true)
    (hslots : BigSlotBridge (F := F) f.fir cert plan g)
    (sIn : StreamInBridge f.fir cert s.world rIn)
    (hlay : BoundLink.DigestWordsLayout f.fir cert dOut cOut idxC entry b)
    (hUnboxed : dataIsPtr f.fir cert (scanFeatures f.fir) dOut = false)
    (hwf : WorldHasFn s.world (qualified (funName g)) [argNm]
      (.letValue (.bind "_b3_ws")
        (.call "Blake3::pack_digest" (some [])
          [.call "Blake3::hash" (some []) [sIn.unwrapExpr argNm]])
        (qualifyExprF F (WitnessIO.fields8ToDigestWordsExpr
          { enumName := dataName dOut, mkCtor := Lower.ctorNameOf idxC cOut.key } "_b3_ws"))))
    (hParam : ∀ fd, f.fir.fun? g = some fd → funParamReps f.fir cert g fd = [rIn])
    (hRet : funRetRep f.fir cert g = .data dOut)
    (hBudgetLe : ∀ d' v0 bytes, sIn.firBytes v0 bytes → bytes.length ≤ 64 * (d' + 1) →
      Blake3.Pure.NativeInput bytes →
      B g [v0] ≤ (linSlope + 1) * (d' + 1) + linSlack)
    (hSpec : ∀ v0 bytes, sIn.firBytes v0 bytes →
      FrontFirSrcRunEq f idx root [v0] (BoundLink.firDigestWords cOut (Aiur.Library.Blake3.hashModel bytes))) :
    CertifiedBindingEntry f.fir cert plan s slope slack maxDepth .blake3HashWords :=
  CertifiedBindingEntry.ofBlake3HashWordsCertifiedLinear hSlope hSlack hMax fc hchk hslots sIn hlay
    hUnboxed hwf hParam hRet fun d' v0 bytes hfb hlen hnat _ =>
      frontFir_hBody_of_callBudget hf hsrc hexp hB (hSpec v0 bytes hfb)
        (hBudgetLe d' v0 bytes hfb hlen hnat)

/-- **`Blake3Linear`-specialized `blake3.hash_words` builder (ZERO `hTermAtDepth`/`hLamClk`/`hAnfClk`):**
automatically discharges `k ≤ (0 + 1) * (d' + 1) + 136` via `Blake3Linear.blake3LinearByteListWords_firDepth_below_natLimit`. -/
def clockedEntry_blake3HashWords_of_blake3LinearBudget
    {cfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {f : IxCC.Recheck.FrontFir} (hf : IxCC.Recheck.runFir cfg Psrc c = .ok f)
    {idx : Nat} {addr : IxCC.Ixon.Address} {root : IxCC.Src.CId} {g : FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root)) (hexp : f.fir.exports[idx]? = some g)
    {B : FunId → List Val → Nat} (hB : IxCC.Fir.FirCallBudget f.fir B)
    {cert : ShapeCert} {plan : BigNatPlan} {s : Generic.Source F} {argNm : String}
    {slope slack maxDepth : Nat} {rIn : Rep} {dOut idxC b : Nat} {cOut : CtorInfo}
    {entry : IxCC.Lam.CtorInfo}
    (hSlack : 136 ≤ slack) (hMax : maxDepth ≤ natLimit)
    (fc : TypedGadgets.FieldCompatible64 F) (hchk : checkBlake3World s = true)
    (hslots : BigSlotBridge (F := F) f.fir cert plan g)
    (sIn : StreamInBridge f.fir cert s.world rIn)
    (hlay : BoundLink.DigestWordsLayout f.fir cert dOut cOut idxC entry b)
    (hUnboxed : dataIsPtr f.fir cert (scanFeatures f.fir) dOut = false)
    (hwf : WorldHasFn s.world (qualified (funName g)) [argNm]
      (.letValue (.bind "_b3_ws")
        (.call "Blake3::pack_digest" (some [])
          [.call "Blake3::hash" (some []) [sIn.unwrapExpr argNm]])
        (qualifyExprF F (WitnessIO.fields8ToDigestWordsExpr
          { enumName := dataName dOut, mkCtor := Lower.ctorNameOf idxC cOut.key } "_b3_ws"))))
    (hParam : ∀ fd, f.fir.fun? g = some fd → funParamReps f.fir cert g fd = [rIn])
    (hRet : funRetRep f.fir cert g = .data dOut)
    (hBudgetLe : ∀ v0 bytes, sIn.firBytes v0 bytes →
      B g [v0] ≤ IxCCAiur.IxVM.Blake3Linear.blake3LinearByteListWordsFirDepth
        (IxCCAiur.IxVM.Wire.byteListOfUInt8List bytes))
    (hSpec : ∀ v0 bytes, sIn.firBytes v0 bytes →
      FrontFirSrcRunEq f idx root [v0]
        (BoundLink.firDigestWords cOut
          (IxCCAiur.IxVM.Blake3Linear.cvOfDigestWords
            (IxCCAiur.IxVM.Blake3Linear.blake3LinearByteListWords
              (IxCCAiur.IxVM.Wire.byteListOfUInt8List bytes))))) :
    CertifiedBindingEntry f.fir cert plan s slope slack maxDepth .blake3HashWords :=
  CertifiedBindingEntry.ofBlake3HashWordsFromBlake3Linear hSlack hMax fc hchk hslots sIn hlay
    hUnboxed hwf hParam hRet fun v0 bytes hfb =>
      frontFir_run_at_callBudget hf hsrc hexp hB (hSpec v0 bytes hfb) (hBudgetLe v0 bytes hfb)

/-- **Zero-`hTermAtDepth` / Zero-`hLamClk` / Zero-`hAnfClk` `CertifiedBindingEntry` for `blake3.hash_leaf33`:** -/
def clockedEntry_blake3HashLeaf33_of_callBudget
    {cfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {f : IxCC.Recheck.FrontFir} (hf : IxCC.Recheck.runFir cfg Psrc c = .ok f)
    {idx : Nat} {addr : IxCC.Ixon.Address} {root : IxCC.Src.CId} {g : FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root)) (hexp : f.fir.exports[idx]? = some g)
    {B : FunId → List Val → Nat} (hB : IxCC.Fir.FirCallBudget f.fir B)
    {cert : ShapeCert} {plan : BigNatPlan} {s : Generic.Source F} {dNm : String}
    {slope slack maxDepth : Nat} {dIn idxIn bIn dOut idxOut bOut : Nat}
    {cIn cOut : CtorInfo} {eIn eOut : IxCC.Lam.CtorInfo}
    (fc : Gadgets.FieldCompatible F) (hchk : checkBytesPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) f.fir cert plan g)
    (hIn : DigestWordsInLayout f.fir cert dIn cIn idxIn eIn bIn)
    (hOut : BoundLink.DigestWordsLayout f.fir cert dOut cOut idxOut eOut bOut)
    (hwf : WorldHasFn s.world (qualified (funName g)) [dNm]
      (unpackDigestWordsBody dIn (Lower.ctorNameOf idxIn cIn.key)
        (dataIsPtr f.fir cert (scanFeatures f.fir) dIn) "d" (.var dNm) fun ed =>
       packDigestWordsBody dOut (Lower.ctorNameOf idxOut cOut.key)
        (dataIsPtr f.fir cert (scanFeatures f.fir) dOut)
        (.call "BytesPrim::blake3_hash_leaf33" (some []) [ed])))
    (hParam : ∀ fd, f.fir.fun? g = some fd → funParamReps f.fir cert g fd = [.data dIn])
    (hRet : funRetRep f.fir cert g = .data dOut)
    (hBudgetLe : ∀ (c' : CtorInfo) (ws : Vector UInt32 8), c'.key = cIn.key →
      B g [firDigestWordsNat c' (ws.toList.map UInt32.toNat)] ≤ slack)
    (hSpec : ∀ (c' : CtorInfo) (ws : Vector UInt32 8), c'.key = cIn.key →
      FrontFirSrcRunEq f idx root
        [firDigestWordsNat c' (ws.toList.map UInt32.toNat)]
        (BoundLink.firDigestWords cOut
          (Aiur.Library.Blake3.hashModel ((0 : UInt8) :: (Blake3.Pure.cvBytes ws).toList)))) :
    CertifiedBindingEntry f.fir cert plan s slope slack maxDepth .blake3HashLeaf33 :=
  CertifiedBindingEntry.ofBlake3HashLeaf33 fc hchk hslots hIn hOut hwf hParam hRet
    fun c' ws hk =>
      frontFir_hBody_of_callBudget_const hf hsrc hexp hB (hSpec c' ws hk) (hBudgetLe c' ws hk)

/-- **`Blake3Linear`-specialized `blake3.hash_leaf33` builder (ZERO `hTermAtDepth`/`hLamClk`/`hAnfClk`):** -/
def clockedEntry_blake3HashLeaf33_of_blake3LinearBudget
    {cfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {f : IxCC.Recheck.FrontFir} (hf : IxCC.Recheck.runFir cfg Psrc c = .ok f)
    {idx : Nat} {addr : IxCC.Ixon.Address} {root : IxCC.Src.CId} {g : FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root)) (hexp : f.fir.exports[idx]? = some g)
    {B : FunId → List Val → Nat} (hB : IxCC.Fir.FirCallBudget f.fir B)
    {cert : ShapeCert} {plan : BigNatPlan} {s : Generic.Source F} {dNm : String}
    {slope slack maxDepth : Nat} {dIn idxIn bIn dOut idxOut bOut : Nat}
    {cIn cOut : CtorInfo} {eIn eOut : IxCC.Lam.CtorInfo}
    (hSlack : 137 ≤ slack)
    (fc : Gadgets.FieldCompatible F) (hchk : checkBytesPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) f.fir cert plan g)
    (hIn : DigestWordsInLayout f.fir cert dIn cIn idxIn eIn bIn)
    (hOut : BoundLink.DigestWordsLayout f.fir cert dOut cOut idxOut eOut bOut)
    (hwf : WorldHasFn s.world (qualified (funName g)) [dNm]
      (unpackDigestWordsBody dIn (Lower.ctorNameOf idxIn cIn.key)
        (dataIsPtr f.fir cert (scanFeatures f.fir) dIn) "d" (.var dNm) fun ed =>
       packDigestWordsBody dOut (Lower.ctorNameOf idxOut cOut.key)
        (dataIsPtr f.fir cert (scanFeatures f.fir) dOut)
        (.call "BytesPrim::blake3_hash_leaf33" (some []) [ed])))
    (hParam : ∀ fd, f.fir.fun? g = some fd → funParamReps f.fir cert g fd = [.data dIn])
    (hRet : funRetRep f.fir cert g = .data dOut)
    (hBudgetLe : ∀ (c' : CtorInfo) (ws : Vector UInt32 8), c'.key = cIn.key →
      let bs := IxCCAiur.IxVM.Wire.byteListOfUInt8List ((0 : UInt8) :: (Blake3.Pure.cvBytes ws).toList)
      B g [firDigestWordsNat c' (ws.toList.map UInt32.toNat)] ≤
        IxCCAiur.IxVM.Blake3Linear.blake3LinearByteListWordsFirDepth bs)
    (hSpec : ∀ (c' : CtorInfo) (ws : Vector UInt32 8), c'.key = cIn.key →
      let bs := IxCCAiur.IxVM.Wire.byteListOfUInt8List ((0 : UInt8) :: (Blake3.Pure.cvBytes ws).toList)
      FrontFirSrcRunEq f idx root
        [firDigestWordsNat c' (ws.toList.map UInt32.toNat)]
        (BoundLink.firDigestWords cOut
          (IxCCAiur.IxVM.Blake3Linear.cvOfDigestWords
            (IxCCAiur.IxVM.Blake3Linear.blake3LinearByteListWords bs)))) :
    CertifiedBindingEntry f.fir cert plan s slope slack maxDepth .blake3HashLeaf33 :=
  CertifiedBindingEntry.ofBlake3HashLeaf33FromBlake3Linear hSlack fc hchk hslots hIn hOut hwf hParam hRet
    fun c' ws hk =>
      frontFir_run_at_callBudget hf hsrc hexp hB (hSpec c' ws hk) (hBudgetLe c' ws hk)

/-- **Zero-`hTermAtDepth` / Zero-`hLamClk` / Zero-`hAnfClk` `CertifiedBindingEntry` for `blake3.hash_node65`:** -/
def clockedEntry_blake3HashNode65_of_callBudget
    {cfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {f : IxCC.Recheck.FrontFir} (hf : IxCC.Recheck.runFir cfg Psrc c = .ok f)
    {idx : Nat} {addr : IxCC.Ixon.Address} {root : IxCC.Src.CId} {g : FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root)) (hexp : f.fir.exports[idx]? = some g)
    {B : FunId → List Val → Nat} (hB : IxCC.Fir.FirCallBudget f.fir B)
    {cert : ShapeCert} {plan : BigNatPlan} {s : Generic.Source F} {lNm rNm : String}
    {slope slack maxDepth : Nat} {dL idxL bL dR idxR bR dOut idxOut bOut : Nat}
    {cL cR cOut : CtorInfo} {eL eR eOut : IxCC.Lam.CtorInfo}
    (fc : Gadgets.FieldCompatible F) (hchk : checkBytesPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) f.fir cert plan g)
    (hL : DigestWordsInLayout f.fir cert dL cL idxL eL bL)
    (hR : DigestWordsInLayout f.fir cert dR cR idxR eR bR)
    (hOut : BoundLink.DigestWordsLayout f.fir cert dOut cOut idxOut eOut bOut)
    (hlr : lNm ≠ rNm)
    (hrFresh : rNm ∉ (List.range 8).map fun i => s!"_bp_{"l"}_{i}")
    (hwf : WorldHasFn s.world (qualified (funName g)) [lNm, rNm]
      (unpackDigestWordsBody dL (Lower.ctorNameOf idxL cL.key)
        (dataIsPtr f.fir cert (scanFeatures f.fir) dL) "l" (.var lNm) fun el =>
       unpackDigestWordsBody dR (Lower.ctorNameOf idxR cR.key)
        (dataIsPtr f.fir cert (scanFeatures f.fir) dR) "r" (.var rNm) fun er =>
       packDigestWordsBody dOut (Lower.ctorNameOf idxOut cOut.key)
        (dataIsPtr f.fir cert (scanFeatures f.fir) dOut)
        (.call "BytesPrim::blake3_hash_node65" (some []) [el, er])))
    (hParam : ∀ fd, f.fir.fun? g = some fd → funParamReps f.fir cert g fd = [.data dL, .data dR])
    (hRet : funRetRep f.fir cert g = .data dOut)
    (hBudgetLe : ∀ (cL' cR' : CtorInfo) (wsL wsR : Vector UInt32 8),
      cL'.key = cL.key → cR'.key = cR.key →
      B g [firDigestWordsNat cL' (wsL.toList.map UInt32.toNat),
           firDigestWordsNat cR' (wsR.toList.map UInt32.toNat)] ≤ slack)
    (hSpec : ∀ (cL' cR' : CtorInfo) (wsL wsR : Vector UInt32 8),
      cL'.key = cL.key → cR'.key = cR.key →
      FrontFirSrcRunEq f idx root
        [firDigestWordsNat cL' (wsL.toList.map UInt32.toNat),
         firDigestWordsNat cR' (wsR.toList.map UInt32.toNat)]
        (BoundLink.firDigestWords cOut
          (Aiur.Library.Blake3.hashModel
            ((1 : UInt8) :: ((Blake3.Pure.cvBytes wsL).toList ++ (Blake3.Pure.cvBytes wsR).toList))))) :
    CertifiedBindingEntry f.fir cert plan s slope slack maxDepth .blake3HashNode65 :=
  CertifiedBindingEntry.ofBlake3HashNode65 fc hchk hslots hL hR hOut hlr hrFresh hwf hParam hRet
    fun cL' cR' wsL wsR hkL hkR =>
      frontFir_hBody_of_callBudget_const hf hsrc hexp hB (hSpec cL' cR' wsL wsR hkL hkR)
        (hBudgetLe cL' cR' wsL wsR hkL hkR)

/-- **`Blake3Linear`-specialized `blake3.hash_node65` builder (ZERO `hTermAtDepth`/`hLamClk`/`hAnfClk`):** -/
def clockedEntry_blake3HashNode65_of_blake3LinearBudget
    {cfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {f : IxCC.Recheck.FrontFir} (hf : IxCC.Recheck.runFir cfg Psrc c = .ok f)
    {idx : Nat} {addr : IxCC.Ixon.Address} {root : IxCC.Src.CId} {g : FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root)) (hexp : f.fir.exports[idx]? = some g)
    {B : FunId → List Val → Nat} (hB : IxCC.Fir.FirCallBudget f.fir B)
    {cert : ShapeCert} {plan : BigNatPlan} {s : Generic.Source F} {lNm rNm : String}
    {slope slack maxDepth : Nat} {dL idxL bL dR idxR bR dOut idxOut bOut : Nat}
    {cL cR cOut : CtorInfo} {eL eR eOut : IxCC.Lam.CtorInfo}
    (hSlack : 138 ≤ slack)
    (fc : Gadgets.FieldCompatible F) (hchk : checkBytesPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) f.fir cert plan g)
    (hL : DigestWordsInLayout f.fir cert dL cL idxL eL bL)
    (hR : DigestWordsInLayout f.fir cert dR cR idxR eR bR)
    (hOut : BoundLink.DigestWordsLayout f.fir cert dOut cOut idxOut eOut bOut)
    (hlr : lNm ≠ rNm)
    (hrFresh : rNm ∉ (List.range 8).map fun i => s!"_bp_{"l"}_{i}")
    (hwf : WorldHasFn s.world (qualified (funName g)) [lNm, rNm]
      (unpackDigestWordsBody dL (Lower.ctorNameOf idxL cL.key)
        (dataIsPtr f.fir cert (scanFeatures f.fir) dL) "l" (.var lNm) fun el =>
       unpackDigestWordsBody dR (Lower.ctorNameOf idxR cR.key)
        (dataIsPtr f.fir cert (scanFeatures f.fir) dR) "r" (.var rNm) fun er =>
       packDigestWordsBody dOut (Lower.ctorNameOf idxOut cOut.key)
        (dataIsPtr f.fir cert (scanFeatures f.fir) dOut)
        (.call "BytesPrim::blake3_hash_node65" (some []) [el, er])))
    (hParam : ∀ fd, f.fir.fun? g = some fd → funParamReps f.fir cert g fd = [.data dL, .data dR])
    (hRet : funRetRep f.fir cert g = .data dOut)
    (hBudgetLe : ∀ (cL' cR' : CtorInfo) (wsL wsR : Vector UInt32 8),
      cL'.key = cL.key → cR'.key = cR.key →
      let bs := IxCCAiur.IxVM.Wire.byteListOfUInt8List
        ((1 : UInt8) :: ((Blake3.Pure.cvBytes wsL).toList ++ (Blake3.Pure.cvBytes wsR).toList))
      B g [firDigestWordsNat cL' (wsL.toList.map UInt32.toNat),
           firDigestWordsNat cR' (wsR.toList.map UInt32.toNat)] ≤
        IxCCAiur.IxVM.Blake3Linear.blake3LinearByteListWordsFirDepth bs)
    (hSpec : ∀ (cL' cR' : CtorInfo) (wsL wsR : Vector UInt32 8),
      cL'.key = cL.key → cR'.key = cR.key →
      let bs := IxCCAiur.IxVM.Wire.byteListOfUInt8List
        ((1 : UInt8) :: ((Blake3.Pure.cvBytes wsL).toList ++ (Blake3.Pure.cvBytes wsR).toList))
      FrontFirSrcRunEq f idx root
        [firDigestWordsNat cL' (wsL.toList.map UInt32.toNat),
         firDigestWordsNat cR' (wsR.toList.map UInt32.toNat)]
        (BoundLink.firDigestWords cOut
          (IxCCAiur.IxVM.Blake3Linear.cvOfDigestWords
            (IxCCAiur.IxVM.Blake3Linear.blake3LinearByteListWords bs)))) :
    CertifiedBindingEntry f.fir cert plan s slope slack maxDepth .blake3HashNode65 :=
  CertifiedBindingEntry.ofBlake3HashNode65FromBlake3Linear hSlack fc hchk hslots hL hR hOut hlr hrFresh
    hwf hParam hRet fun cL' cR' wsL wsR hkL hkR =>
      frontFir_run_at_callBudget hf hsrc hexp hB (hSpec cL' cR' wsL wsR hkL hkR)
        (hBudgetLe cL' cR' wsL wsR hkL hkR)

/-! #### 6.3d: Concrete Witness `FrontFir` → `hBody` Discharge & Master 23-Binding Assembly -/

/-- **Concrete 19-Function Witness `FrontFir` Discharge:**
whenever a certified front run `Recheck.runFir cfg Psrc c = .ok f` produces
`f.fir = concretePrimBytesFirProg`, `concretePrim19Program_callBudget` discharges ALL 19
`ixvm.prim.*` + `ixvm.bytes.*` `hBody` clock obligations directly from `FrontFirSrcRunEq`
at `(slope = 0, slack = 1)` with ZERO `hLamClk`/`hAnfClk`! -/
theorem concretePrim19Program_frontFir_all19_hBody
    {cfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {f : IxCC.Recheck.FrontFir} (hf : IxCC.Recheck.runFir cfg Psrc c = .ok f)
    (hFirEq : f.fir = concretePrimBytesFirProg)
    {slope slack : Nat} (hSlack : 1 ≤ slack) :
    (∀ {idx : Nat} {addr : IxCC.Ixon.Address} {root : IxCC.Src.CId} {g : FunId},
      g < 15 → f.src.roots[idx]? = some (addr, root) → f.fir.exports[idx]? = some g →
      ∀ {firArgs : List Val} {firOut : Val},
        FrontFirSrcRunEq f idx root firArgs firOut →
        ∃ k, k ≤ slack ∧ IxCC.Fir.run f.fir k g firArgs = .ok firOut) ∧
    (∀ {idx : Nat} {addr : IxCC.Ixon.Address} {root : IxCC.Src.CId},
      f.src.roots[idx]? = some (addr, root) → f.fir.exports[idx]? = some 15 →
      ∀ {d' : Nat} {sa : List UInt8} {firOut : Val},
        sa.length ≤ d' →
        FrontFirSrcRunEq f idx root [firByteList concreteCNil concreteCCons sa] firOut →
        ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧
          IxCC.Fir.run f.fir k 15 [firByteList concreteCNil concreteCCons sa] = .ok firOut) ∧
    (∀ {idx : Nat} {addr : IxCC.Ixon.Address} {root : IxCC.Src.CId},
      f.src.roots[idx]? = some (addr, root) → f.fir.exports[idx]? = some 16 →
      ∀ {d' : Nat} {sa sb : List UInt8} {firOut : Val},
        sa.length ≤ d' →
        FrontFirSrcRunEq f idx root
          [firByteList concreteCNil concreteCCons sa, firByteList concreteCNil concreteCCons sb] firOut →
        ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧
          IxCC.Fir.run f.fir k 16
            [firByteList concreteCNil concreteCCons sa, firByteList concreteCNil concreteCCons sb] = .ok firOut) ∧
    (∀ {idx : Nat} {addr : IxCC.Ixon.Address} {root : IxCC.Src.CId},
      f.src.roots[idx]? = some (addr, root) → f.fir.exports[idx]? = some 17 →
      ∀ {d' : Nat} {sa sb : List UInt8} {firOut : Val},
        KernelPrimSpec.bytesCommonPrefixLen sa sb ≤ d' →
        FrontFirSrcRunEq f idx root
          [firByteList concreteCNil concreteCCons sa, firByteList concreteCNil concreteCCons sb] firOut →
        ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧
          IxCC.Fir.run f.fir k 17
            [firByteList concreteCNil concreteCCons sa, firByteList concreteCNil concreteCCons sb] = .ok firOut) ∧
    (∀ {idx : Nat} {addr : IxCC.Ixon.Address} {root : IxCC.Src.CId},
      f.src.roots[idx]? = some (addr, root) → f.fir.exports[idx]? = some 18 →
      ∀ {d' : Nat} {bs : List UInt8} {firOut : Val},
        (∃ cs : List Char, cs.flatMap String.utf8EncodeChar = bs ∧ cs.length ≤ d' ∧ bs.length ≤ 4 * d') →
        FrontFirSrcRunEq f idx root [firByteList concreteCNil concreteCCons bs] firOut →
        ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧
          IxCC.Fir.run f.fir k 18 [firByteList concreteCNil concreteCCons bs] = .ok firOut) := by
  have hB : IxCC.Fir.FirCallBudget f.fir concretePrim19Budget :=
    hFirEq ▸ concretePrim19Program_callBudget
  have hne : concreteCNil.key ≠ concreteCCons.key := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro idx addr root g hg hsrc hexp firArgs firOut hSpec
    exact frontFir_hBody_of_callBudget_const hf hsrc hexp hB hSpec (by
      simp only [concretePrim19Budget, hg, ↓reduceIte]; exact hSlack)
  · intro idx addr root hsrc hexp d' sa firOut hlen hSpec
    exact frontFir_hBody_of_callBudget hf hsrc hexp hB hSpec (by
      have hM := valMeasure_firByteList concretePrimBytesFirProg.known hne sa
      have h1 : d' + 1 ≤ (slope + 1) * (d' + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos slope)
      simp [concretePrim19Budget, hM]
      omega)
  · intro idx addr root hsrc hexp d' sa sb firOut hlen hSpec
    exact frontFir_hBody_of_callBudget hf hsrc hexp hB hSpec (by
      have hM := valMeasure_firByteList concretePrimBytesFirProg.known hne sa
      have h1 : d' + 1 ≤ (slope + 1) * (d' + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos slope)
      simp [concretePrim19Budget, hM]
      omega)
  · intro idx addr root hsrc hexp d' sa sb firOut hpref hSpec
    exact frontFir_hBody_of_callBudget hf hsrc hexp hB hSpec (by
      have hM := valCommonPrefixMeasure_firByteList hne sa sb
      have h1 : d' + 1 ≤ (slope + 1) * (d' + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos slope)
      simp [concretePrim19Budget, hM]
      omega)
  · intro idx addr root hsrc hexp d' bs firOut ⟨cs, hflat, hcsLen, _⟩ hSpec
    exact frontFir_hBody_of_callBudget hf hsrc hexp hB hSpec (by
      have hM := valUtf8DecodeSteps_firByteList hne bs
      have hsteps : utf8DecodeSteps bs = cs.length := hflat ▸ utf8DecodeSteps_flatMap cs
      have h1 : d' + 1 ≤ (slope + 1) * (d' + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos slope)
      simp [concretePrim19Budget, hM, hsteps]
      omega)

/-- **Concrete 4-Function `Blake3Linear` Witness `FrontFir` Discharge:**
whenever a certified front run `Recheck.runFir cfg Psrc c = .ok f` produces
`f.fir = concreteBlake3LinearFirProg`, `concreteBlake3LinearFirProg_callBudget` discharges ALL 4
`blake3.*` `hBody` clock obligations directly from `FrontFirSrcRunEq` at any `(slope ≥ 1, slack ≥ 11)`
(strictly inside `(slope = 63, slack = 256)`) with ZERO `hLamClk`/`hAnfClk`/`hTermAtDepth`! -/
theorem concreteBlake3LinearFirProg_frontFir_all4_hBody
    {cfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {f : IxCC.Recheck.FrontFir} (hf : IxCC.Recheck.runFir cfg Psrc c = .ok f)
    (hFirEq : f.fir = concreteBlake3LinearFirProg)
    {slope slack : Nat} (hSlope : 1 ≤ slope) (hSlack : 11 ≤ slack) :
    (∀ {idx : Nat} {addr : IxCC.Ixon.Address} {root : IxCC.Src.CId},
      f.src.roots[idx]? = some (addr, root) → f.fir.exports[idx]? = some 17 →
      ∀ {d' : Nat} {bs : List UInt8} {firOut : Val},
        d' < natLimit → bs.length ≤ 64 * (d' + 1) →
        FrontFirSrcRunEq f idx root [firByteList concreteCNil concreteCCons bs] firOut →
        ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧
          IxCC.Fir.run f.fir k 17 [firByteList concreteCNil concreteCCons bs] = .ok firOut) ∧
    (∀ {idx : Nat} {addr : IxCC.Ixon.Address} {root : IxCC.Src.CId},
      f.src.roots[idx]? = some (addr, root) → f.fir.exports[idx]? = some 18 →
      ∀ {d' : Nat} {bs : List UInt8} {firOut : Val},
        d' < natLimit → bs.length ≤ 64 * (d' + 1) →
        FrontFirSrcRunEq f idx root [firByteList concreteCNil concreteCCons bs] firOut →
        ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧
          IxCC.Fir.run f.fir k 18 [firByteList concreteCNil concreteCCons bs] = .ok firOut) ∧
    (∀ {idx : Nat} {addr : IxCC.Ixon.Address} {root : IxCC.Src.CId},
      f.src.roots[idx]? = some (addr, root) → f.fir.exports[idx]? = some 19 →
      ∀ {d firOut : Val},
        FrontFirSrcRunEq f idx root [d] firOut →
        ∃ k, k ≤ slack ∧ IxCC.Fir.run f.fir k 19 [d] = .ok firOut) ∧
    (∀ {idx : Nat} {addr : IxCC.Ixon.Address} {root : IxCC.Src.CId},
      f.src.roots[idx]? = some (addr, root) → f.fir.exports[idx]? = some 20 →
      ∀ {dL dR firOut : Val},
        FrontFirSrcRunEq f idx root [dL, dR] firOut →
        ∃ k, k ≤ slack ∧ IxCC.Fir.run f.fir k 20 [dL, dR] = .ok firOut) := by
  have hB : IxCC.Fir.FirCallBudget f.fir concreteBlake3LinearBudget :=
    hFirEq ▸ concreteBlake3LinearFirProg_callBudget
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro idx addr root hsrc hexp d' bs firOut hd' hlen hSpec
    have hBound := (concreteBlake3LinearBudget_all4_linear d' hd' bs hlen .erased .erased .erased).1
    have hMono : IxCC.Recheck.linearClock 1 8 d' ≤ (slope + 1) * (d' + 1) + slack := by
      unfold IxCC.Recheck.linearClock
      have hmul : (1 + 1) * (d' + 1) ≤ (slope + 1) * (d' + 1) :=
        Nat.mul_le_mul_right _ (Nat.add_le_add_right hSlope 1)
      omega
    exact frontFir_hBody_of_callBudget hf hsrc hexp hB hSpec (Nat.le_trans hBound hMono)
  · intro idx addr root hsrc hexp d' bs firOut hd' hlen hSpec
    have hBound := (concreteBlake3LinearBudget_all4_linear d' hd' bs hlen .erased .erased .erased).2.1
    have hMono : IxCC.Recheck.linearClock 1 9 d' ≤ (slope + 1) * (d' + 1) + slack := by
      unfold IxCC.Recheck.linearClock
      have hmul : (1 + 1) * (d' + 1) ≤ (slope + 1) * (d' + 1) :=
        Nat.mul_le_mul_right _ (Nat.add_le_add_right hSlope 1)
      omega
    exact frontFir_hBody_of_callBudget hf hsrc hexp hB hSpec (Nat.le_trans hBound hMono)
  · intro idx addr root hsrc hexp d firOut hSpec
    exact frontFir_hBody_of_callBudget_const hf hsrc hexp hB hSpec (by
      simp only [concreteBlake3LinearBudget]; omega)
  · intro idx addr root hsrc hexp dL dR firOut hSpec
    exact frontFir_hBody_of_callBudget_const hf hsrc hexp hB hSpec (by
      simp only [concreteBlake3LinearBudget]; omega)

/-- **Master 23-Binding `FrontFir` + `ClockedFrontBounds` → `BigBoundHookBelow` Assembly:**
given any certified front run `Recheck.runFir cfg Psrc c = .ok f` and all 23 `CertifiedBindingEntry`
witnesses constructed via Section 6's zero-`hLamClk`/`hAnfClk`/`hTermAtDepth` builders, packages
the complete `CertifiedBindings23Cert` and emits `BigBoundHookBelow` across all 23 bindings. -/
def clockedCertifiedBindings23Cert_of_frontFir
    {cfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {f : IxCC.Recheck.FrontFir} (_hf : IxCC.Recheck.runFir cfg Psrc c = .ok f)
    {cert : ShapeCert} {plan : BigNatPlan} {s : Generic.Source F}
    {slope slack maxDepth : Nat}
    (hMaxDepth : maxDepth ≤ natLimit)
    (hBlake3World : checkBlake3World s = true)
    (hBytesPrimWorld : checkBytesPrimWorld s = true)
    (hKernelPrimWorld : checkKernelPrimWorld s = true)
    (bBlake3Hash       : CertifiedBindingEntry f.fir cert plan s slope slack maxDepth .blake3Hash)
    (bBlake3HashWords  : CertifiedBindingEntry f.fir cert plan s slope slack maxDepth .blake3HashWords)
    (bBlake3HashLeaf33 : CertifiedBindingEntry f.fir cert plan s slope slack maxDepth .blake3HashLeaf33)
    (bBlake3HashNode65 : CertifiedBindingEntry f.fir cert plan s slope slack maxDepth .blake3HashNode65)
    (bDigestWordsEq    : CertifiedBindingEntry f.fir cert plan s slope slack maxDepth .bytesDigestWordsEq)
    (bByteCrumbs4      : CertifiedBindingEntry f.fir cert plan s slope slack maxDepth .bytesByteCrumbs4)
    (bIntNeg           : CertifiedBindingEntry f.fir cert plan s slope slack maxDepth .primIntNeg)
    (bIntNatAbs        : CertifiedBindingEntry f.fir cert plan s slope slack maxDepth .primIntNatAbs)
    (bIntAdd           : CertifiedBindingEntry f.fir cert plan s slope slack maxDepth .primIntAdd)
    (bIntSub           : CertifiedBindingEntry f.fir cert plan s slope slack maxDepth .primIntSub)
    (bIntMul           : CertifiedBindingEntry f.fir cert plan s slope slack maxDepth .primIntMul)
    (bIntEdiv          : CertifiedBindingEntry f.fir cert plan s slope slack maxDepth .primIntEdiv)
    (bIntEmod          : CertifiedBindingEntry f.fir cert plan s slope slack maxDepth .primIntEmod)
    (bIntBdiv          : CertifiedBindingEntry f.fir cert plan s slope slack maxDepth .primIntBdiv)
    (bIntBmod          : CertifiedBindingEntry f.fir cert plan s slope slack maxDepth .primIntBmod)
    (bIntPow           : CertifiedBindingEntry f.fir cert plan s slope slack maxDepth .primIntPow)
    (bBitVecToNat      : CertifiedBindingEntry f.fir cert plan s slope slack maxDepth .primBitVecToNat)
    (bBitVecUlt        : CertifiedBindingEntry f.fir cert plan s slope slack maxDepth .primBitVecUlt)
    (bStrEq            : CertifiedBindingEntry f.fir cert plan s slope slack maxDepth .primStrEq)
    (bStrAppend        : CertifiedBindingEntry f.fir cert plan s slope slack maxDepth .primStrAppend)
    (bStrByteSize      : CertifiedBindingEntry f.fir cert plan s slope slack maxDepth .primStrByteSize)
    (bStrLastChar      : CertifiedBindingEntry f.fir cert plan s slope slack maxDepth .primStrLastChar)
    (bStrUtf8Encode    : CertifiedBindingEntry f.fir cert plan s slope slack maxDepth .primStrUtf8Encode) :
    CertifiedBindings23Cert f.fir cert plan s slope slack maxDepth :=
  CertifiedBindings23Cert.of23
    hMaxDepth hBlake3World hBytesPrimWorld hKernelPrimWorld
    bBlake3Hash bBlake3HashWords bBlake3HashLeaf33 bBlake3HashNode65
    bDigestWordsEq bByteCrumbs4
    bIntNeg bIntNatAbs bIntAdd bIntSub bIntMul bIntEdiv bIntEmod bIntBdiv bIntBmod bIntPow
    bBitVecToNat bBitVecUlt
    bStrEq bStrAppend bStrByteSize bStrLastChar bStrUtf8Encode

/-- **Master 22-Binding `FrontFir` + `ClockedFrontBounds` → `CertifiedBindings23Cert` Assembly:**
matches `tools/ixvm-c.certified-bindings.json` (22 certified bindings, with `blake3.hash` absent)
without requiring a `blake3.hash` witness. -/
def clockedCertifiedBindings22Cert_of_frontFir
    {cfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {f : IxCC.Recheck.FrontFir} (_hf : IxCC.Recheck.runFir cfg Psrc c = .ok f)
    {cert : ShapeCert} {plan : BigNatPlan} {s : Generic.Source F}
    {slope slack maxDepth : Nat}
    (hMaxDepth : maxDepth ≤ natLimit)
    (hBlake3World : checkBlake3World s = true)
    (hBytesPrimWorld : checkBytesPrimWorld s = true)
    (hKernelPrimWorld : checkKernelPrimWorld s = true)
    (bBlake3HashWords  : CertifiedBindingEntry f.fir cert plan s slope slack maxDepth .blake3HashWords)
    (bBlake3HashLeaf33 : CertifiedBindingEntry f.fir cert plan s slope slack maxDepth .blake3HashLeaf33)
    (bBlake3HashNode65 : CertifiedBindingEntry f.fir cert plan s slope slack maxDepth .blake3HashNode65)
    (bDigestWordsEq    : CertifiedBindingEntry f.fir cert plan s slope slack maxDepth .bytesDigestWordsEq)
    (bByteCrumbs4      : CertifiedBindingEntry f.fir cert plan s slope slack maxDepth .bytesByteCrumbs4)
    (bIntNeg           : CertifiedBindingEntry f.fir cert plan s slope slack maxDepth .primIntNeg)
    (bIntNatAbs        : CertifiedBindingEntry f.fir cert plan s slope slack maxDepth .primIntNatAbs)
    (bIntAdd           : CertifiedBindingEntry f.fir cert plan s slope slack maxDepth .primIntAdd)
    (bIntSub           : CertifiedBindingEntry f.fir cert plan s slope slack maxDepth .primIntSub)
    (bIntMul           : CertifiedBindingEntry f.fir cert plan s slope slack maxDepth .primIntMul)
    (bIntEdiv          : CertifiedBindingEntry f.fir cert plan s slope slack maxDepth .primIntEdiv)
    (bIntEmod          : CertifiedBindingEntry f.fir cert plan s slope slack maxDepth .primIntEmod)
    (bIntBdiv          : CertifiedBindingEntry f.fir cert plan s slope slack maxDepth .primIntBdiv)
    (bIntBmod          : CertifiedBindingEntry f.fir cert plan s slope slack maxDepth .primIntBmod)
    (bIntPow           : CertifiedBindingEntry f.fir cert plan s slope slack maxDepth .primIntPow)
    (bBitVecToNat      : CertifiedBindingEntry f.fir cert plan s slope slack maxDepth .primBitVecToNat)
    (bBitVecUlt        : CertifiedBindingEntry f.fir cert plan s slope slack maxDepth .primBitVecUlt)
    (bStrEq            : CertifiedBindingEntry f.fir cert plan s slope slack maxDepth .primStrEq)
    (bStrAppend        : CertifiedBindingEntry f.fir cert plan s slope slack maxDepth .primStrAppend)
    (bStrByteSize      : CertifiedBindingEntry f.fir cert plan s slope slack maxDepth .primStrByteSize)
    (bStrLastChar      : CertifiedBindingEntry f.fir cert plan s slope slack maxDepth .primStrLastChar)
    (bStrUtf8Encode    : CertifiedBindingEntry f.fir cert plan s slope slack maxDepth .primStrUtf8Encode) :
    CertifiedBindings23Cert f.fir cert plan s slope slack maxDepth :=
  CertifiedBindings23Cert.of22NoBlake3Hash
    hMaxDepth hBlake3World hBytesPrimWorld hKernelPrimWorld
    bBlake3HashWords bBlake3HashLeaf33 bBlake3HashNode65
    bDigestWordsEq bByteCrumbs4
    bIntNeg bIntNatAbs bIntAdd bIntSub bIntMul bIntEdiv bIntEmod bIntBdiv bIntBmod bIntPow
    bBitVecToNat bBitVecUlt
    bStrEq bStrAppend bStrByteSize bStrLastChar bStrUtf8Encode

/-- Direct `BigBoundHookBelow` corollary for `clockedCertifiedBindings23Cert_of_frontFir`. -/
theorem clockedCertifiedBindings23_bigBoundHookBelow_of_frontFir
    {cfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {f : IxCC.Recheck.FrontFir} (_hf : IxCC.Recheck.runFir cfg Psrc c = .ok f)
    {cert : ShapeCert} {plan : BigNatPlan} {s : Generic.Source F}
    {slope slack maxDepth : Nat}
    (bundle : CertifiedBindings23Cert f.fir cert plan s slope slack maxDepth) :
    BigBoundHookBelow f.fir cert plan s.world (bundle.bindings23.map Prod.fst)
      (some (slope, slack)) maxDepth :=
  certifiedBindings23_bigBoundHookBelow bundle

/-- Subset-generalized `BigBoundHookBelow` corollary supporting both 22-binding and 23-binding
bundles in any `FunId` order. -/
theorem clockedCertifiedBindings22_bigBoundHookBelow_of_frontFir_subset
    {cfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {f : IxCC.Recheck.FrontFir} (_hf : IxCC.Recheck.runFir cfg Psrc c = .ok f)
    {cert : ShapeCert} {plan : BigNatPlan} {s : Generic.Source F}
    {slope slack maxDepth : Nat}
    (bundle : CertifiedBindings23Cert f.fir cert plan s slope slack maxDepth)
    {boundFids : List FunId}
    (hSub : ∀ fid ∈ boundFids, fid ∈ bundle.bindings23.map Prod.fst) :
    BigBoundHookBelow f.fir cert plan s.world boundFids (some (slope, slack)) maxDepth :=
  certifiedBindings23_bigBoundHookBelow_of_subset bundle hSub

end ClockedFrontBoundsCertified23

/-! ### Subsection 6.4: Mechanical Axiom Fences for All 62 Wave 16 Public Theorems & Builders (`⊆ [propext, Classical.choice, Quot.sound]`) -/

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.concretePrim19Program_checkDepthTable_15' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms concretePrim19Program_checkDepthTable_15

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.concretePrim15DepthTable_lookup' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms concretePrim15DepthTable_lookup

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.concretePrim19Program_compress_o1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms concretePrim19Program_compress_o1

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.concretePrim19Program_checkStructRec_strByteSize' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms concretePrim19Program_checkStructRec_strByteSize

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.concretePrim19Program_checkStructRec_strAppend' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms concretePrim19Program_checkStructRec_strAppend

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.concretePrim19Program_checkStructRec_strEq_arg0' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms concretePrim19Program_checkStructRec_strEq_arg0

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.concretePrim19Program_checkStructRec_strEq_arg1' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms concretePrim19Program_checkStructRec_strEq_arg1

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.valMeasure_firByteList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms valMeasure_firByteList

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.valMeasure_of_firByteListVal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms valMeasure_of_firByteListVal

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.concretePrim19Program_compress_strByteSize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms concretePrim19Program_compress_strByteSize

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.concretePrim19Program_compress_strAppend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms concretePrim19Program_compress_strAppend

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.valCommonPrefixMeasure_firByteList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms valCommonPrefixMeasure_firByteList

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.valUtf8DecodeSteps_firByteList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms valUtf8DecodeSteps_firByteList

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.concretePrim19Program_compress_strEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms concretePrim19Program_compress_strEq

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.concretePrim19Program_compress_strLastChar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms concretePrim19Program_compress_strLastChar

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.concretePrim19Program_callBudget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms concretePrim19Program_callBudget

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.concretePrim19Program_frontFir_forward_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms concretePrim19Program_frontFir_forward_eq

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.concreteBlake3LinearFirProg_checkDepthTable_dag' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms concreteBlake3LinearFirProg_checkDepthTable_dag

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.concreteBlake3LinearFirProg_checkStructRec_mergeLoop' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms concreteBlake3LinearFirProg_checkStructRec_mergeLoop

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.concreteBlake3LinearFirProg_checkStructRec_finalizeStack' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms concreteBlake3LinearFirProg_checkStructRec_finalizeStack

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.concreteBlake3LinearFirProg_boolPins' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms concreteBlake3LinearFirProg_boolPins

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.concreteBlake3LinearFirProg_callBudget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms concreteBlake3LinearFirProg_callBudget

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.concreteBlake3LinearBudget_all4_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms concreteBlake3LinearBudget_all4_linear

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.concreteBlake3LinearFirProg_frontFir_forward_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms concreteBlake3LinearFirProg_frontFir_forward_eq

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.frontFir_hBody_of_checkDepthTable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms frontFir_hBody_of_checkDepthTable

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.frontFir_hBody_of_checkStructRecFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms frontFir_hBody_of_checkStructRecFun

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.frontFir_run_at_callBudget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms frontFir_run_at_callBudget

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.frontFir_hBody_of_callBudget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms frontFir_hBody_of_callBudget

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.frontFir_hBody_of_callBudget_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms frontFir_hBody_of_callBudget_const

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.clockedEntry_bitVecToNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clockedEntry_bitVecToNat

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.clockedEntry_bitVecUlt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clockedEntry_bitVecUlt

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.clockedEntry_byteCrumbs4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clockedEntry_byteCrumbs4

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.clockedEntry_digestWordsEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clockedEntry_digestWordsEq

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.clockedEntry_intNatAbs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clockedEntry_intNatAbs

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.clockedEntry_intNeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clockedEntry_intNeg

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.clockedEntry_intAdd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clockedEntry_intAdd

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.clockedEntry_intSub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clockedEntry_intSub

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.clockedEntry_intMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clockedEntry_intMul

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.clockedEntry_intEdiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clockedEntry_intEdiv

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.clockedEntry_intEmod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clockedEntry_intEmod

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.clockedEntry_intBdiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clockedEntry_intBdiv

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.clockedEntry_intBmod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clockedEntry_intBmod

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.clockedEntry_intPow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clockedEntry_intPow

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.clockedEntry_strUtf8Encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clockedEntry_strUtf8Encode

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.clockedEntry_strByteSizeBigNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clockedEntry_strByteSizeBigNat

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.clockedEntry_strByteSizeField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clockedEntry_strByteSizeField

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.clockedEntry_strAppend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clockedEntry_strAppend

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.clockedEntry_strEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clockedEntry_strEq

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.clockedEntry_strLastChar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clockedEntry_strLastChar

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.clockedEntry_strLastCharBigNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clockedEntry_strLastCharBigNat

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.clockedEntry_blake3Hash_of_callBudget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clockedEntry_blake3Hash_of_callBudget

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.clockedEntry_blake3Hash_of_blake3LinearBudget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clockedEntry_blake3Hash_of_blake3LinearBudget

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.clockedEntry_blake3HashWords_of_callBudget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clockedEntry_blake3HashWords_of_callBudget

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.clockedEntry_blake3HashWords_of_blake3LinearBudget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clockedEntry_blake3HashWords_of_blake3LinearBudget

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.clockedEntry_blake3HashLeaf33_of_callBudget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clockedEntry_blake3HashLeaf33_of_callBudget

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.clockedEntry_blake3HashLeaf33_of_blake3LinearBudget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clockedEntry_blake3HashLeaf33_of_blake3LinearBudget

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.clockedEntry_blake3HashNode65_of_callBudget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clockedEntry_blake3HashNode65_of_callBudget

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.clockedEntry_blake3HashNode65_of_blake3LinearBudget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clockedEntry_blake3HashNode65_of_blake3LinearBudget

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.concretePrim19Program_frontFir_all19_hBody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms concretePrim19Program_frontFir_all19_hBody

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.concreteBlake3LinearFirProg_frontFir_all4_hBody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms concreteBlake3LinearFirProg_frontFir_all4_hBody

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.clockedCertifiedBindings23Cert_of_frontFir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clockedCertifiedBindings23Cert_of_frontFir

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.clockedCertifiedBindings23_bigBoundHookBelow_of_frontFir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clockedCertifiedBindings23_bigBoundHookBelow_of_frontFir

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.clockedCertifiedBindings22Cert_of_frontFir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clockedCertifiedBindings22Cert_of_frontFir

/-- info: 'IxCC.AiurBackend.CertifiedBindings23Concrete.clockedCertifiedBindings22_bigBoundHookBelow_of_frontFir_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clockedCertifiedBindings22_bigBoundHookBelow_of_frontFir_subset

end IxCC.AiurBackend.CertifiedBindings23Concrete
