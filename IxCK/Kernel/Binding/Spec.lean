module

public import IxCK.Kernel.Roles
public import IxCK.Kernel.StdAxioms
public import IxCK.Kernel.Rules.Derived
public import IxCK.Kernel.Rules.Transport
public import IxCK.Kernel.Verify.Rules.StoreClosed
public import IxCK.Kernel.Verify.PropWhen
public import IxCK.Kernel.Verify.EnvPreds

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

@[expose] public section

/-! # Standalone role-binding specification helpers (`Ix.Kernel.Binding.Spec`)

Self-contained `IxCK`-only definitions shared across the certified native-op
equation reduction modules (`EqnsKit`, `Defs`, `IntEqns`, `StrEqns`,
`BitVecEqns`): anonymous kernel expression aliases, positional level-parameter
renaming, the 80-group role validation schedule, role-specification lookup,
`Bool` / `Nat`-operation / standard-axiom shape predicates, and the certified
`PrimEqnEnv` contract for the 18 equation-specified `Int`, `String`/`Char`,
and `BitVec` native operations. -/

namespace Ix.Kernel.Binding

open Ix.Kernel (Role Env EnvExt Expr Level LevelParam Key ConstantInfo ConstantVal
  BinderMeta ReducibilityHint boolName boolTrueName boolFalseName
  natOpStoredOk natOpStored natOpTyPinned propextName propextA choiceName choiceA stdAxiomOk)
open Ix.Kernel.Rules (Red)

/-! ## Anonymous kernel aliases and positional universe parameters -/

abbrev KExpr := Expr .anon
abbrev KLevel := Level
abbrev KKey := Key .anon

/-- Positional levels `[param 0, …, param (n - 1)]` for `ps`. -/
def posLevels (ps : List LevelParam) : List KLevel :=
  (List.range ps.length).map Level.param

/-- A stored term with its constant's level parameters renamed to positional
indices `0, …, ps.length - 1`. -/
def posOf (ps : List LevelParam) (e : KExpr) : KExpr :=
  e.instantiateLevelParams ps (posLevels ps)

/-- Canonical binder metadata for a codomain of sort `ℓ`. -/
def bmeta (ℓ : KLevel) : BinderMeta :=
  { pw := ℓ.zeronessOf }

/-! ## Role validation schedule (80 groups) -/

/-- The 80 role groups, by their representative first role, in validation order. -/
def groupOrder : List Role :=
  [.nat, .eq, .punit, .empty, .false, .quot, .bool, .natPred, .natAdd, .natSub,
   .natMul, .natPow, .natBeq, .natBle, .true, .and, .iff, .nonempty, .propext, .choice,
   .sorryAx, .trustCompiler, .reduceBool, .reduceNat, .ofReduceBool, .ofReduceNat,
   .notProp, .decidable, .natLe, .int, .intLe, .bitVec, .byteArray,
   .natDiv, .natMod, .natGcd, .natLand, .natLor, .natXor, .natShiftLeft, .natShiftRight,
   .char, .string, .list, .charOfNat, .stringOfList,
   .decidableDecide, .ofDecideEqTrue, .ofDecideEqFalse, .natDecEq, .natDecLe, .natDecLt,
   .intNegOfNat, .intSubNatNat, .intNeg, .intAdd, .intSub, .intMul, .intNatAbs, .intEdiv,
   .intEmod, .intPow, .bitVecToNat, .bitVecUlt, .stringDecEq, .stringToByteArray,
   .listAppend, .stringAppend, .ifThenElse, .intDecEq, .intDecLe, .intDecLt, .intBmod, .intBdiv,
   .charUtf8Size, .stringUtf8ByteSize, .stringBack, .outParam, .optParam, .autoParam]

/-- The 80 role groups, expanded via `Role.block`, in validation order. -/
def groups : List (List Role) :=
  groupOrder.map Role.block

/-- The position of `r`'s group in `orderedGroups` (or `orderedGroups.length` if absent). -/
def groupOf (r : Role) (orderedGroups : List (List Role) := groups) : Nat :=
  (orderedGroups.findIdx? (·.contains r)).getD orderedGroups.length

set_option maxRecDepth 100000 in
theorem groupOf_lt_80 (ro : Role) : groupOf ro < 80 := by
  cases ro <;> decide

/-! ## Role specification classification and anchors -/

/-- The universe parameters and type declared for `r` by `Role.spec`. -/
def specDecl (r : Role) : Option (List LevelParam × KExpr) :=
  match r.spec (md := .anon) with
  | .block decls =>
    (decls.find? fun ci => ci.name == (Key.role r : KKey)).map fun ci =>
      (ci.toConstantVal.levelParams, ci.toConstantVal.type)
  | .anchor n ty => some (List.range n, ty)
  | .ops ty _ => some ([], ty)
  | .axiom n (some ty) => some (List.range n, ty)
  | .axiom _ none => none
  | .eqns n ty _ => some (List.range n, ty)
  | .wrapper _ => none

/-- A role's specified type with its universe parameters instantiated positionally. -/
def specTypeRaw (r : Role) : Option KExpr :=
  (specDecl r).map fun d =>
    d.2.instantiateLevelParams d.1 ((List.range d.1.length).map Level.param)

/-- The bound anchors validated alongside equation role `r`. -/
def eqnsAnchorsOf : Role → List Role
  | .decidableDecide => [.decidable, .decidableIsTrue, .decidableIsFalse, .notProp]
  | .natDecLe => [.natLe]
  | .intNegOfNat => [.int, .intOfNat, .intNegSucc]
  | .bitVecToNat => [.bitVec, .bitVecOfNat]
  | .stringToByteArray => [.byteArray, .byteArrayEmpty]
  | .intDecLe => [.intLe]
  | _ => []

/-- Specification dispatch tag for `Role.spec`: `0` block, `1` anchor, `2` ops,
`3` standard axiom, `4` inert axiom, `5` equations, `6` wrapper. -/
def roleSpecKindNat (ro : Role) : Nat :=
  match ro.spec (md := .anon) with
  | .block .. => 0
  | .anchor .. => 1
  | .ops .. => 2
  | .axiom .. => if ro.inert then 4 else 3
  | .eqns .. => 5
  | .wrapper .. => 6

/-- The sixteen anchors whose bound constants are walked during validation. -/
def anchorWalked (ro : Role) : Bool :=
  ([Role.bool, .boolFalse, .boolTrue, .boolRec, .and, .andIntro, .andRec,
    .list, .listNil, .listCons, .string, .stringOfList, .char, .charOfNat,
    .ofDecideEqTrue, .ofDecideEqFalse]).contains ro

/-! ## Stored `Bool`, `Nat`-operation, and standard-axiom shape predicates -/

/-- `Bool` is stored with no level parameters and type `Sort 1`. -/
def BoolPinned (env : Env .anon) : Prop :=
  ∃ ci, env.find? boolName = some ci ∧ ci.toConstantVal.levelParams = [] ∧
    ci.toConstantVal.type = .sort (.succ .zero)

/-- The `Bool` constructors are stored with no level parameters. -/
def BoolCtorsStored (env : Env .anon) : Prop :=
  (∃ ci, env.find? boolTrueName = some ci ∧ ci.toConstantVal.levelParams = []) ∧
    ∃ ci, env.find? boolFalseName = some ci ∧ ci.toConstantVal.levelParams = []

/-- The `Bool` constructors are stored at type `Bool`. -/
def BoolCtorsTyped (env : Env .anon) : Prop :=
  (∃ ci, env.find? boolTrueName = some ci ∧ ci.toConstantVal.type = .const boolName []) ∧
    ∃ ci, env.find? boolFalseName = some ci ∧ ci.toConstantVal.type = .const boolName []

theorem BoolPinned.mono {env env' : Env .anon} (h : EnvExt env env') (hb : BoolPinned env) :
    BoolPinned env' := by
  obtain ⟨ci, hf, hl, ht⟩ := hb
  exact ⟨ci, h.find hf, hl, ht⟩

theorem BoolCtorsStored.mono {env env' : Env .anon} (h : EnvExt env env')
    (hb : BoolCtorsStored env) : BoolCtorsStored env' := by
  obtain ⟨⟨a, ha, hla⟩, ⟨b, hb', hlb⟩⟩ := hb
  exact ⟨⟨a, h.find ha, hla⟩, ⟨b, h.find hb', hlb⟩⟩

theorem BoolCtorsTyped.mono {env env' : Env .anon} (h : EnvExt env env')
    (hb : BoolCtorsTyped env) : BoolCtorsTyped env' := by
  obtain ⟨⟨a, ha, hla⟩, ⟨b, hb', hlb⟩⟩ := hb
  exact ⟨⟨a, h.find ha, hla⟩, ⟨b, h.find hb', hlb⟩⟩

theorem natOpStoredOk_inv {env : Env .anon} {n : KKey} (h : natOpStoredOk env n = true) :
    ∃ cv v hint, env.find? n = some (.defnInfo cv v hint) ∧ cv.levelParams = [] ∧
      natOpTyPinned env n cv.type = true := by
  unfold Ix.Kernel.natOpStoredOk at h
  cases hf : env.find? n with
  | none => rw [hf] at h; exact nomatch h
  | some ci =>
    rw [hf] at h
    cases ci with
    | defnInfo cv v hint =>
      have h' : (cv.levelParams.isEmpty && natOpTyPinned env n cv.type) = true := h
      simp only [Bool.and_eq_true, List.isEmpty_iff] at h'
      exact ⟨cv, v, hint, rfl, h'.1, h'.2⟩
    | _ => exact nomatch h

theorem natOpStored_of_storedOk {env : Env .anon} {n : KKey} (hs : natOpStoredOk env n = true) :
    natOpStored env n = true := by
  obtain ⟨cv, v, hint, hf, -, -⟩ := natOpStoredOk_inv hs
  simp [Ix.Kernel.natOpStored, hf]

/-- `Iff` is stored as the `propext` check reads it. -/
def IffPinned (env : Env .anon) : Prop :=
  ∀ cvA : ConstantVal .anon, cvA.name = propextName →
    ConstantVal.matchesPin cvA propextA = true →
    stdAxiomOk env cvA = true

/-- `Nonempty` is stored as the `Classical.choice` check reads it. -/
def NonemptyPinned (env : Env .anon) : Prop :=
  ∀ cvA : ConstantVal .anon, cvA.name = choiceName →
    ConstantVal.matchesPin cvA choiceA = true →
    stdAxiomOk env cvA = true

/-! ## Signed integer literal expression and certified `PrimEqnEnv` contract -/

/-- Canonical kernel expression for a signed integer: `Int.ofNat n` or
`Int.negSucc n` applied to a `Nat` literal. -/
def intLitExpr : Int → KExpr
  | .ofNat n => .app (.const (.role .intOfNat) []) (.lit (.natVal n))
  | .negSucc n => .app (.const (.role .intNegSucc) []) (.lit (.natVal n))

/-- Certified primitive reductions from validated equation groups (`g ≥ 46`):
storage witnesses for the constructor anchors and operations together with
`Rules.Red` derivations for all 18 equation-specified `Int`, `String`/`Char`,
and `BitVec` operations at every depth. -/
structure PrimEqnEnv (env : Env .anon) : Prop where
  intOfNatStored : ∃ ci, env.find? (.role .intOfNat) = some ci
  intNegSuccStored : ∃ ci, env.find? (.role .intNegSucc) = some ci
  intOpStored : ∀ r : Role,
    r ∈ [.intNeg, .intNatAbs, .intAdd, .intSub, .intMul, .intEdiv, .intEmod, .intPow, .intBmod, .intBdiv] →
    ∃ ci, env.find? (.role r) = some ci
  intNeg : ∀ d (x : Int),
    Red env d (.app (.const (.role .intNeg) []) (intLitExpr x)) (intLitExpr (-x))
  intNatAbs : ∀ d (x : Int),
    Red env d (.app (.const (.role .intNatAbs) []) (intLitExpr x)) (.lit (.natVal x.natAbs))
  intAdd : ∀ d (x y : Int),
    Red env d (.app (.app (.const (.role .intAdd) []) (intLitExpr x)) (intLitExpr y))
      (intLitExpr (x + y))
  intSub : ∀ d (x y : Int),
    Red env d (.app (.app (.const (.role .intSub) []) (intLitExpr x)) (intLitExpr y))
      (intLitExpr (x - y))
  intMul : ∀ d (x y : Int),
    Red env d (.app (.app (.const (.role .intMul) []) (intLitExpr x)) (intLitExpr y))
      (intLitExpr (x * y))
  intEdiv : ∀ d (x y : Int),
    Red env d (.app (.app (.const (.role .intEdiv) []) (intLitExpr x)) (intLitExpr y))
      (intLitExpr (x.ediv y))
  intEmod : ∀ d (x y : Int),
    Red env d (.app (.app (.const (.role .intEmod) []) (intLitExpr x)) (intLitExpr y))
      (intLitExpr (x.emod y))
  intPow : ∀ d (x : Int) (n : Nat), n ≤ 2 ^ 24 →
    (x.natAbs > 2 → n > 1 → Nat.shiftRight x.natAbs (16777216 / n) = 0) →
    Red env d (.app (.app (.const (.role .intPow) []) (intLitExpr x)) (.lit (.natVal n)))
      (intLitExpr (x ^ n))
  intBmod : ∀ d (x : Int) (m : Nat),
    Red env d (.app (.app (.const (.role .intBmod) []) (intLitExpr x)) (.lit (.natVal m)))
      (intLitExpr (x.bmod m))
  intBdiv : ∀ d (x : Int) (m : Nat),
    Red env d (.app (.app (.const (.role .intBdiv) []) (intLitExpr x)) (.lit (.natVal m)))
      (intLitExpr (x.bdiv m))
  strOpStored : ∀ r : Role,
    r ∈ [.stringUtf8ByteSize, .stringBack, .stringToByteArray, .stringDecEq, .stringAppend,
      .charUtf8Size] →
    ∃ ci, env.find? (.role r) = some ci
  charOfNatStored : ∃ ci, env.find? (.role .charOfNat) = some ci
  byteArrayEmptyStored : ∃ ci, env.find? (.role .byteArrayEmpty) = some ci
  stringStored : ∃ ci, env.find? (.role .string) = some ci
  eqStored : ∃ ci, env.find? (.role .eq) = some ci
  eqReflStored : ∃ ci, env.find? (.role .eqRefl) = some ci
  decidableIsTrueStored : ∃ ci, env.find? (.role .decidableIsTrue) = some ci
  charUtf8Size : ∀ d (c : Char),
    Red env d
      (.app (.const (.role .charUtf8Size) []) (.app (.const (.role .charOfNat) []) (.lit (.natVal c.toNat))))
      (.lit (.natVal c.utf8Size))
  strUtf8ByteSize : ∀ d (s : String),
    Red env d (.app (.const (.role .stringUtf8ByteSize) []) (.lit (.strVal s)))
      (.lit (.natVal s.utf8ByteSize))
  strBack : ∀ d (s : String),
    Red env d (.app (.const (.role .stringBack) []) (.lit (.strVal s)))
      (.app (.const (.role .charOfNat) []) (.lit (.natVal (s.toList.getLastD 'A').toNat)))
  strToByteArrayEmpty : ∀ d,
    Red env d (.app (.const (.role .stringToByteArray) []) (.lit (.strVal "")))
      (.const (.role .byteArrayEmpty) [])
  strDecEqRefl : ∀ d (s : String),
    Red env d (.app (.app (.const (.role .stringDecEq) []) (.lit (.strVal s))) (.lit (.strVal s)))
      (.app (.app (.const (.role .decidableIsTrue) [])
        (.app (.app (.app (.const (.role .eq) [.succ .zero]) (.const (.role .string) []))
          (.lit (.strVal s))) (.lit (.strVal s))))
        (.app (.app (.const (.role .eqRefl) [.succ .zero]) (.const (.role .string) []))
          (.lit (.strVal s))))
  strAppend : ∀ d (s₁ s₂ : String),
    Red env d (.app (.app (.const (.role .stringAppend) []) (.lit (.strVal s₁))) (.lit (.strVal s₂)))
      (.lit (.strVal (s₁ ++ s₂)))
  bitVecOpStored : ∀ r : Role, r ∈ [.bitVecToNat, .bitVecUlt] →
    ∃ ci, env.find? (.role r) = some ci
  bitVecOfNatStored : ∃ ci, env.find? (.role .bitVecOfNat) = some ci
  bitVecToNat : ∀ d (w n : Nat), w ≤ 2 ^ 24 →
    Red env d
      (.app (.app (.const (.role .bitVecToNat) []) (.lit (.natVal w)))
        (.app (.app (.const (.role .bitVecOfNat) []) (.lit (.natVal w))) (.lit (.natVal n))))
      (.lit (.natVal (n % 2 ^ w)))
  bitVecUlt : ∀ d (w n₁ n₂ : Nat), w ≤ 2 ^ 24 →
    Red env d
      (.app (.app (.app (.const (.role .bitVecUlt) []) (.lit (.natVal w)))
        (.app (.app (.const (.role .bitVecOfNat) []) (.lit (.natVal w))) (.lit (.natVal n₁))))
        (.app (.app (.const (.role .bitVecOfNat) []) (.lit (.natVal w))) (.lit (.natVal n₂))))
      (.const (if n₁ % 2 ^ w < n₂ % 2 ^ w then boolTrueName else boolFalseName) [])

theorem PrimEqnEnv.weaken {env env' : Env .anon} (h : PrimEqnEnv env)
    (hext : EnvExt env env') : PrimEqnEnv env' where
  intOfNatStored := let ⟨ci, hci⟩ := h.intOfNatStored; ⟨ci, hext.find hci⟩
  intNegSuccStored := let ⟨ci, hci⟩ := h.intNegSuccStored; ⟨ci, hext.find hci⟩
  intOpStored := fun r hr => let ⟨ci, hci⟩ := h.intOpStored r hr; ⟨ci, hext.find hci⟩
  intNeg := fun d x => Red.weaken hext (h.intNeg d x)
  intNatAbs := fun d x => Red.weaken hext (h.intNatAbs d x)
  intAdd := fun d x y => Red.weaken hext (h.intAdd d x y)
  intSub := fun d x y => Red.weaken hext (h.intSub d x y)
  intMul := fun d x y => Red.weaken hext (h.intMul d x y)
  intEdiv := fun d x y => Red.weaken hext (h.intEdiv d x y)
  intEmod := fun d x y => Red.weaken hext (h.intEmod d x y)
  intPow := fun d x n hn hbit => Red.weaken hext (h.intPow d x n hn hbit)
  intBmod := fun d x m => Red.weaken hext (h.intBmod d x m)
  intBdiv := fun d x m => Red.weaken hext (h.intBdiv d x m)
  strOpStored := fun r hr => let ⟨ci, hci⟩ := h.strOpStored r hr; ⟨ci, hext.find hci⟩
  charOfNatStored := let ⟨ci, hci⟩ := h.charOfNatStored; ⟨ci, hext.find hci⟩
  byteArrayEmptyStored := let ⟨ci, hci⟩ := h.byteArrayEmptyStored; ⟨ci, hext.find hci⟩
  stringStored := let ⟨ci, hci⟩ := h.stringStored; ⟨ci, hext.find hci⟩
  eqStored := let ⟨ci, hci⟩ := h.eqStored; ⟨ci, hext.find hci⟩
  eqReflStored := let ⟨ci, hci⟩ := h.eqReflStored; ⟨ci, hext.find hci⟩
  decidableIsTrueStored := let ⟨ci, hci⟩ := h.decidableIsTrueStored; ⟨ci, hext.find hci⟩
  charUtf8Size := fun d c => Red.weaken hext (h.charUtf8Size d c)
  strUtf8ByteSize := fun d s => Red.weaken hext (h.strUtf8ByteSize d s)
  strBack := fun d s => Red.weaken hext (h.strBack d s)
  strToByteArrayEmpty := fun d => Red.weaken hext (h.strToByteArrayEmpty d)
  strDecEqRefl := fun d s => Red.weaken hext (h.strDecEqRefl d s)
  strAppend := fun d s₁ s₂ => Red.weaken hext (h.strAppend d s₁ s₂)
  bitVecOpStored := fun r hr => let ⟨ci, hci⟩ := h.bitVecOpStored r hr; ⟨ci, hext.find hci⟩
  bitVecOfNatStored := let ⟨ci, hci⟩ := h.bitVecOfNatStored; ⟨ci, hext.find hci⟩
  bitVecToNat := fun d w n hw => Red.weaken hext (h.bitVecToNat d w n hw)
  bitVecUlt := fun d w n₁ n₂ hw => Red.weaken hext (h.bitVecUlt d w n₁ n₂ hw)

end Ix.Kernel.Binding
