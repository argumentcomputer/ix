import IxCCAiur.CertifiedBindings23
import IxCC.Src.Proof.NatMap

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

end IxCC.AiurBackend.CertifiedBindings23Concrete
