module

public import IxCK.Kernel.Rules.Transport

@[expose] public section

/-!
# Certified non-`Nat` primitive reduction contracts (`PrimEqn`)

Defines the mode-polymorphic role-key names, enable configuration (`PrimEnable`),
and equation-backed `Rules.Red` contracts (`IntPrimEqns`, `BitVecPrimEqns`,
`StrPrimEqns`, `PrimEnableValid`) for the 18 equation-specified non-`Nat` native
operations (10 `Int`, 2 `BitVec`, 6 `String`/`Char`).

The 19th non-`Nat` native operation (`String.ofList` folding) requires no
equation contract: it uses `Rules.Red.strLitFold` directly under
`strLitSupported env = true`.

Every predicate is purely in `Ix.Kernel.Rules` with zero new axioms or rules;
environment weakening (`*.weaken`) preserves each contract across every
declaration that does not introduce a fresh enabled primitive operation.
-/

namespace Ix.Kernel

open Ix.Kernel.Rules

/-! ## Role keys for non-`Nat` primitive operations and output constructors -/

/-- The name `Int.ofNat`. -/
abbrev intOfNatName : Key md := roleKey .intOfNat

/-- The name `Int.negSucc`. -/
abbrev intNegSuccName : Key md := roleKey .intNegSucc

/-- The name `Int.neg`. -/
abbrev intNegName : Key md := roleKey .intNeg

/-- The name `Int.add`. -/
abbrev intAddName : Key md := roleKey .intAdd

/-- The name `Int.sub`. -/
abbrev intSubName : Key md := roleKey .intSub

/-- The name `Int.mul`. -/
abbrev intMulName : Key md := roleKey .intMul

/-- The name `Int.natAbs`. -/
abbrev intNatAbsName : Key md := roleKey .intNatAbs

/-- The name `Int.ediv`. -/
abbrev intEdivName : Key md := roleKey .intEdiv

/-- The name `Int.emod`. -/
abbrev intEmodName : Key md := roleKey .intEmod

/-- The name `Int.pow`. -/
abbrev intPowName : Key md := roleKey .intPow

/-- The name `Int.bmod`. -/
abbrev intBmodName : Key md := roleKey .intBmod

/-- The name `Int.bdiv`. -/
abbrev intBdivName : Key md := roleKey .intBdiv

/-- The name `BitVec.ofNat`. -/
abbrev bitVecOfNatName : Key md := roleKey .bitVecOfNat

/-- The name `BitVec.toNat`. -/
abbrev bitVecToNatName : Key md := roleKey .bitVecToNat

/-- The name `BitVec.ult`. -/
abbrev bitVecUltName : Key md := roleKey .bitVecUlt

/-- The name `String.decEq`. -/
abbrev stringDecEqName : Key md := roleKey .stringDecEq

/-- The name `ByteArray.empty`. -/
abbrev byteArrayEmptyName : Key md := roleKey .byteArrayEmpty

/-- The name `String.toByteArray`. -/
abbrev stringToByteArrayName : Key md := roleKey .stringToByteArray

/-- The name `String.append`. -/
abbrev stringAppendName : Key md := roleKey .stringAppend

/-- The name `Char.utf8Size`. -/
abbrev charUtf8SizeName : Key md := roleKey .charUtf8Size

/-- The name `String.utf8ByteSize`. -/
abbrev stringUtf8ByteSizeName : Key md := roleKey .stringUtf8ByteSize

/-- The name `String.back`. -/
abbrev stringBackName : Key md := roleKey .stringBack

/-- The name `Decidable.isTrue`. -/
abbrev decidableIsTrueName : Key md := roleKey .decidableIsTrue

/-- The 10 equation-specified `Int` primitive operations. -/
def intPrimOpNames : List (Key md) :=
  [intNegName, intNatAbsName, intAddName, intSubName, intMulName,
   intEdivName, intEmodName, intPowName, intBmodName, intBdivName]

/-- The 2 equation-specified `BitVec` primitive operations. -/
def bitVecPrimOpNames : List (Key md) :=
  [bitVecToNatName, bitVecUltName]

/-- The 6 equation-specified `String`/`Char` primitive operations. -/
def strPrimOpNames : List (Key md) :=
  [stringUtf8ByteSizeName, stringBackName, stringToByteArrayName,
   stringDecEqName, stringAppendName, charUtf8SizeName]

/-! ## Canonical signed-integer literal expression -/

/-- The canonical kernel expression for a signed integer: `Int.ofNat n` or
`Int.negSucc n` applied to a `Nat` literal. -/
def intLitExpr : Int → Expr md
  | .ofNat n => .app (.const intOfNatName []) (.lit (.natVal n))
  | .negSucc n => .app (.const intNegSuccName []) (.lit (.natVal n))

/-! ## Per-family enable configuration -/

/-- Family enable gates for native primitive reductions in `CoreFast`/`CoreFinal`.
All four non-`Nat` gates default to `false` so standalone checking without a validated
binding frontier is bit-for-bit identical to the `Nat`-only core.
`natOps` defaults to `true` (certified owned `Nat` ops `41..55`) and is cleared when
an uncertified `Nat` op role (`41..55`) is installed via `advanceAssumedListFinal`
without `natAssumed = true` (validators `3`/`10`, Finding 55).
`natAssumed` defaults to `false` (fail-closed) and is set to `true` only when a
verified `Binding` claim certifies all assumed `Nat` ops (validators `4`/`11`). -/
structure PrimEnable where
  int : Bool := false
  bitVec : Bool := false
  str : Bool := false
  strOfList : Bool := false
  natOps : Bool := true
  natAssumed : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- Disabled configuration (no non-`Nat` native reductions active). -/
def PrimEnable.none : PrimEnable := {}

/-- True iff at least one non-`Nat` primitive family gate is enabled. -/
@[inline] def PrimEnable.any (p : PrimEnable) : Bool :=
  p.int || p.bitVec || p.str || p.strOfList

/-! ## Equation-backed `Rules.Red` contracts per family -/

/-- Certified `Rules.Red` contracts for the 10 equation-specified `Int` operations,
conditional on the operation key being stored in `env`. -/
structure IntPrimEqns (env : Env md) : Prop where
  intNeg : ∀ d (x : Int),
    (env.find? intNegName).isSome = true →
    Red env d (.app (.const intNegName []) (intLitExpr x)) (intLitExpr (-x))
  intNatAbs : ∀ d (x : Int),
    (env.find? intNatAbsName).isSome = true →
    Red env d (.app (.const intNatAbsName []) (intLitExpr x)) (.lit (.natVal x.natAbs))
  intAdd : ∀ d (x y : Int),
    (env.find? intAddName).isSome = true →
    Red env d (.app (.app (.const intAddName []) (intLitExpr x)) (intLitExpr y))
      (intLitExpr (x + y))
  intSub : ∀ d (x y : Int),
    (env.find? intSubName).isSome = true →
    Red env d (.app (.app (.const intSubName []) (intLitExpr x)) (intLitExpr y))
      (intLitExpr (x - y))
  intMul : ∀ d (x y : Int),
    (env.find? intMulName).isSome = true →
    Red env d (.app (.app (.const intMulName []) (intLitExpr x)) (intLitExpr y))
      (intLitExpr (x * y))
  intEdiv : ∀ d (x y : Int),
    (env.find? intEdivName).isSome = true →
    Red env d (.app (.app (.const intEdivName []) (intLitExpr x)) (intLitExpr y))
      (intLitExpr (x.ediv y))
  intEmod : ∀ d (x y : Int),
    (env.find? intEmodName).isSome = true →
    Red env d (.app (.app (.const intEmodName []) (intLitExpr x)) (intLitExpr y))
      (intLitExpr (x.emod y))
  intPow : ∀ d (x : Int) (n : Nat), n ≤ 16777216 →
    (x.natAbs > 2 → n > 1 → Nat.shiftRight x.natAbs (16777216 / n) = 0) →
    (env.find? intPowName).isSome = true →
    Red env d (.app (.app (.const intPowName []) (intLitExpr x)) (.lit (.natVal n)))
      (intLitExpr (x ^ n))
  intBmod : ∀ d (x : Int) (m : Nat),
    (env.find? intBmodName).isSome = true →
    Red env d (.app (.app (.const intBmodName []) (intLitExpr x)) (.lit (.natVal m)))
      (intLitExpr (x.bmod m))
  intBdiv : ∀ d (x : Int) (m : Nat),
    (env.find? intBdivName).isSome = true →
    Red env d (.app (.app (.const intBdivName []) (intLitExpr x)) (.lit (.natVal m)))
      (intLitExpr (x.bdiv m))

/-- Certified `Rules.Red` contracts for the 2 equation-specified `BitVec` operations,
conditional on the operation key being stored in `env`. -/
structure BitVecPrimEqns (env : Env md) : Prop where
  bitVecToNat : ∀ d (w n : Nat), w ≤ 16777216 →
    (env.find? bitVecToNatName).isSome = true →
    Red env d
      (.app (.app (.const bitVecToNatName []) (.lit (.natVal w)))
        (.app (.app (.const bitVecOfNatName []) (.lit (.natVal w))) (.lit (.natVal n))))
      (.lit (.natVal (n % 2 ^ w)))
  bitVecUlt : ∀ d (w n₁ n₂ : Nat), w ≤ 16777216 →
    (env.find? bitVecUltName).isSome = true →
    Red env d
      (.app (.app (.app (.const bitVecUltName []) (.lit (.natVal w)))
        (.app (.app (.const bitVecOfNatName []) (.lit (.natVal w))) (.lit (.natVal n₁))))
        (.app (.app (.const bitVecOfNatName []) (.lit (.natVal w))) (.lit (.natVal n₂))))
      (.const (if n₁ % 2 ^ w < n₂ % 2 ^ w then boolTrueName else boolFalseName) [])

/-- Certified `Rules.Red` contracts for the 6 equation-specified `String`/`Char`
operations, conditional on the operation key being stored in `env`. -/
structure StrPrimEqns (env : Env md) : Prop where
  charUtf8Size : ∀ d (c : Char),
    (env.find? charUtf8SizeName).isSome = true →
    Red env d
      (.app (.const charUtf8SizeName []) (.app (.const charOfNatName []) (.lit (.natVal c.toNat))))
      (.lit (.natVal c.utf8Size))
  strUtf8ByteSize : ∀ d (s : String),
    (env.find? stringUtf8ByteSizeName).isSome = true →
    Red env d (.app (.const stringUtf8ByteSizeName []) (.lit (.strVal s)))
      (.lit (.natVal s.utf8ByteSize))
  strBack : ∀ d (s : String),
    (env.find? stringBackName).isSome = true →
    Red env d (.app (.const stringBackName []) (.lit (.strVal s)))
      (.app (.const charOfNatName []) (.lit (.natVal (s.toList.getLastD 'A').toNat)))
  strToByteArrayEmpty : ∀ d,
    (env.find? stringToByteArrayName).isSome = true →
    Red env d (.app (.const stringToByteArrayName []) (.lit (.strVal "")))
      (.const byteArrayEmptyName [])
  strDecEqRefl : ∀ d (s : String),
    (env.find? stringDecEqName).isSome = true →
    Red env d (.app (.app (.const stringDecEqName []) (.lit (.strVal s))) (.lit (.strVal s)))
      (.app (.app (.const decidableIsTrueName [])
        (.app (.app (.app (.const eqName [.succ .zero]) (.const stringName []))
          (.lit (.strVal s))) (.lit (.strVal s))))
        (.app (.app (.const eqReflName [.succ .zero]) (.const stringName []))
          (.lit (.strVal s))))
  strAppend : ∀ d (s₁ s₂ : String),
    (env.find? stringAppendName).isSome = true →
    Red env d (.app (.app (.const stringAppendName []) (.lit (.strVal s₁))) (.lit (.strVal s₂)))
      (.lit (.strVal (s₁ ++ s₂)))

/-- Combined validity predicate for a `PrimEnable` configuration against `env`:
each enabled equation-specified family carries its certified `Rules.Red` contract.
`p.strOfList` needs no assumption because `Rules.Red.strLitFold` holds unconditionally. -/
def PrimEnableValid (p : PrimEnable) (env : Env md) : Prop :=
  (p.int = true → IntPrimEqns env) ∧
  (p.bitVec = true → BitVecPrimEqns env) ∧
  (p.str = true → StrPrimEqns env)

/-! ## Empty-environment and weakening lemmas -/

theorem IntPrimEqns.empty : IntPrimEqns (Env.empty : Env md) where
  intNeg := fun _ _ h => nomatch h
  intNatAbs := fun _ _ h => nomatch h
  intAdd := fun _ _ _ h => nomatch h
  intSub := fun _ _ _ h => nomatch h
  intMul := fun _ _ _ h => nomatch h
  intEdiv := fun _ _ _ h => nomatch h
  intEmod := fun _ _ _ h => nomatch h
  intPow := fun _ _ _ _ _ h => nomatch h
  intBmod := fun _ _ _ h => nomatch h
  intBdiv := fun _ _ _ h => nomatch h

theorem BitVecPrimEqns.empty : BitVecPrimEqns (Env.empty : Env md) where
  bitVecToNat := fun _ _ _ _ h => nomatch h
  bitVecUlt := fun _ _ _ _ _ h => nomatch h

theorem StrPrimEqns.empty : StrPrimEqns (Env.empty : Env md) where
  charUtf8Size := fun _ _ h => nomatch h
  strUtf8ByteSize := fun _ _ h => nomatch h
  strBack := fun _ _ h => nomatch h
  strToByteArrayEmpty := fun _ h => nomatch h
  strDecEqRefl := fun _ _ h => nomatch h
  strAppend := fun _ _ _ h => nomatch h

theorem PrimEnableValid.none (env : Env md) : PrimEnableValid PrimEnable.none env :=
  ⟨nofun, nofun, nofun⟩

theorem PrimEnableValid.empty (p : PrimEnable) : PrimEnableValid p (Env.empty : Env md) :=
  ⟨fun _ => IntPrimEqns.empty, fun _ => BitVecPrimEqns.empty, fun _ => StrPrimEqns.empty⟩

theorem IntPrimEqns.weaken {env env' : Env md} (hext : EnvExt env env')
    (hno : ∀ k ∈ intPrimOpNames, env'.find? k = env.find? k)
    (h : IntPrimEqns env) : IntPrimEqns env' where
  intNeg := fun d x hf =>
    Red.weaken hext (h.intNeg d x (hno intNegName (by simp [intPrimOpNames]) ▸ hf))
  intNatAbs := fun d x hf =>
    Red.weaken hext (h.intNatAbs d x (hno intNatAbsName (by simp [intPrimOpNames]) ▸ hf))
  intAdd := fun d x y hf =>
    Red.weaken hext (h.intAdd d x y (hno intAddName (by simp [intPrimOpNames]) ▸ hf))
  intSub := fun d x y hf =>
    Red.weaken hext (h.intSub d x y (hno intSubName (by simp [intPrimOpNames]) ▸ hf))
  intMul := fun d x y hf =>
    Red.weaken hext (h.intMul d x y (hno intMulName (by simp [intPrimOpNames]) ▸ hf))
  intEdiv := fun d x y hf =>
    Red.weaken hext (h.intEdiv d x y (hno intEdivName (by simp [intPrimOpNames]) ▸ hf))
  intEmod := fun d x y hf =>
    Red.weaken hext (h.intEmod d x y (hno intEmodName (by simp [intPrimOpNames]) ▸ hf))
  intPow := fun d x n hn hbit hf =>
    Red.weaken hext (h.intPow d x n hn hbit (hno intPowName (by simp [intPrimOpNames]) ▸ hf))
  intBmod := fun d x m hf =>
    Red.weaken hext (h.intBmod d x m (hno intBmodName (by simp [intPrimOpNames]) ▸ hf))
  intBdiv := fun d x m hf =>
    Red.weaken hext (h.intBdiv d x m (hno intBdivName (by simp [intPrimOpNames]) ▸ hf))

theorem BitVecPrimEqns.weaken {env env' : Env md} (hext : EnvExt env env')
    (hno : ∀ k ∈ bitVecPrimOpNames, env'.find? k = env.find? k)
    (h : BitVecPrimEqns env) : BitVecPrimEqns env' where
  bitVecToNat := fun d w n hw hf =>
    Red.weaken hext (h.bitVecToNat d w n hw (hno bitVecToNatName (by simp [bitVecPrimOpNames]) ▸ hf))
  bitVecUlt := fun d w n₁ n₂ hw hf =>
    Red.weaken hext (h.bitVecUlt d w n₁ n₂ hw (hno bitVecUltName (by simp [bitVecPrimOpNames]) ▸ hf))

theorem StrPrimEqns.weaken {env env' : Env md} (hext : EnvExt env env')
    (hno : ∀ k ∈ strPrimOpNames, env'.find? k = env.find? k)
    (h : StrPrimEqns env) : StrPrimEqns env' where
  charUtf8Size := fun d c hf =>
    Red.weaken hext (h.charUtf8Size d c (hno charUtf8SizeName (by simp [strPrimOpNames]) ▸ hf))
  strUtf8ByteSize := fun d s hf =>
    Red.weaken hext (h.strUtf8ByteSize d s (hno stringUtf8ByteSizeName (by simp [strPrimOpNames]) ▸ hf))
  strBack := fun d s hf =>
    Red.weaken hext (h.strBack d s (hno stringBackName (by simp [strPrimOpNames]) ▸ hf))
  strToByteArrayEmpty := fun d hf =>
    Red.weaken hext (h.strToByteArrayEmpty d (hno stringToByteArrayName (by simp [strPrimOpNames]) ▸ hf))
  strDecEqRefl := fun d s hf =>
    Red.weaken hext (h.strDecEqRefl d s (hno stringDecEqName (by simp [strPrimOpNames]) ▸ hf))
  strAppend := fun d s₁ s₂ hf =>
    Red.weaken hext (h.strAppend d s₁ s₂ (hno stringAppendName (by simp [strPrimOpNames]) ▸ hf))

theorem PrimEnableValid.weaken {p : PrimEnable} {env env' : Env md}
    (hext : EnvExt env env')
    (hnoInt : p.int = true → ∀ k ∈ intPrimOpNames, env'.find? k = env.find? k)
    (hnoBv : p.bitVec = true → ∀ k ∈ bitVecPrimOpNames, env'.find? k = env.find? k)
    (hnoStr : p.str = true → ∀ k ∈ strPrimOpNames, env'.find? k = env.find? k)
    (h : PrimEnableValid p env) : PrimEnableValid p env' :=
  ⟨fun hi => (h.1 hi).weaken hext (hnoInt hi),
   fun hb => (h.2.1 hb).weaken hext (hnoBv hb),
   fun hs => (h.2.2 hs).weaken hext (hnoStr hs)⟩

end Ix.Kernel
