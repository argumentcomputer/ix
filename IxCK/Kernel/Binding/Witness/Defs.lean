import IxCK.Kernel.Binding.BitVecEqns
import IxCK.Kernel.Ixon.RoleTable
import IxCK.Kernel.Ingress.Records
import IxCK.Kernel.Denotes
import IxCK.Kernel.Verify.IndexedEnv
import IxCK.Kernel.Verify.SubstFast
import IxCK.Kernel.Verify.Silent
import IxCK.Kernel.Verify.BlockRel.Nat
import IxCK.Kernel.Verify.BlockRel.PureEval
import IxCK.Kernel.Verify.Inductives.StructBody
import IxCK.Kernel.Checker.NativeFast

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-! # Synthetic 108-role witness for `IxCK.Kernel.Binding`

Constructs a minimal, self-contained synthetic 108-role `IxCK` environment
(`synthDecls`, `synthEvidences`, `synthEnv`) and canonical 108-role `RoleTable`
(`synthRoleTable`) witnessing non-vacuity of the entire `IxCK.Kernel.Binding`
specification:

1. **Canonical 108-role `RoleTable`**: binds all 108 `Role`s to distinct 32-byte
   addresses with valid evidence matching `Role.spec.evidenceAllowed`, passes
   `RoleTable.wireWF`, round-trips through `RoleTable.toBytes`/`ofBytes`, and
   passes `RoleTable.check = .ok ()`.
2. **Kernel-checked 108-role environment**: installs all 6 pinned basis blocks,
   7 direct native inductives (`Bool`, `And`, `Iff`, `Nonempty`, `Decidable`,
   `Int`, `List`), `propext` and `Classical.choice`, all 6 inert declarations
   (`sorryAx` and the 5 compiler-trust declarations), all 7 structural and 8
   certificate-checked well-founded `Nat` operations, all string-literal support
   anchors, and all 30 equation-specified definitions with their certificates.
   Checked by `Ix.Kernel.checkDeclsSilentAllPre` (`Core` + `Silent`),
   yielding `∀ (V : Type w) [SetTheory V], Nonempty (Model V synthEnv)` and
   `Consistent synthEnv`.
3. **Full `Binding` witness**: discharges `BaseKit synthEnv`,
   `Ix.Kernel.strLitSupported synthEnv = true`, `Shapes (· < 77) synthEnv`, and
   `PrimEqnEnv synthEnv` (via `primEqnEnv_of_shapes`), using standard axioms
   `[propext, Classical.choice, Quot.sound]` only. -/

namespace Ix.Kernel.Binding

open Ix.Kernel (Role RoleTable Evidence Evidences Env Expr Level LevelParam Key
  ConstantInfo ConstantVal Declaration BinderMeta ReducibilityHint PropWhen
  RecRule IndCaps ProjTable BasisKind CheckMode
  eqName eqReflName eqRecName eqA eqReflA
  natName natZeroName natSuccName natRecName natA natZeroA natSuccA
  punitName punitUnitName punitRecName emptyName falseName falseRecName
  boolName boolFalseName boolTrueName trueName trueIntroName
  andName andIntroName iffName iffIntroName iffRecName
  nonemptyName nonemptyIntroName nonemptyRecName
  listName listNilName listConsName charName charOfNatName stringName stringOfListName
  propextName choiceName propextA choiceA
  natPredName natAddName natSubName natMulName natPowName natBeqName natBleName
  natDivName natModName natGcdName natLandName natLorName natXorName
  natShiftLeftName natShiftRightName
  trustCompilerSpecTy reduceBoolSpecTy reduceNatSpecTy
  ofReduceBoolSpecTy ofReduceNatSpecTy
  specNum specC specEq1 specNat specBool specTrue specFalse specZero specSucc specTwo specOne
  specDec specDecide specNot specInt specOfNat specNegSucc specNatOp
  specChar specCharList specCharNil specCharCons specCharOfNat specString specOfList
  intLtP bmodIte
  recCtorKinds nativeCtors4 structRecTyR structRecRhsR)
open Ix.Kernel.Rules (DefEq)
open SetTheory

/-! ## Synthetic addresses and keys -/

/-- Build a canonical 64-byte synthetic address tagged by `(tag, idx)`. -/
def synthAddr (tag idx : UInt8) : Address :=
  ⟨ByteArray.mk (#[tag, idx] ++ Array.replicate 62 0)⟩

/-- Helper constant key in `.anon` mode (disjoint from all role keys). -/
def helperKey (id : UInt8) : KKey := .id (synthAddr 0x42 id)

/-! ## Helper constant keys (unique IDs `0x01..0x3F`) -/

def decRecKey : KKey := helperKey 0x01
def intRecKey : KKey := helperKey 0x02
def listRecKey : KKey := helperKey 0x03

def divFuelKey : KKey := helperKey 0x10
def modFuelKey : KKey := helperKey 0x11
def gcdFuelKey : KKey := helperKey 0x12
def bitFuelKey : KKey := helperKey 0x13

def mkDecKey : KKey := helperKey 0x14
def decideMkDecKey : KKey := helperKey 0x15
def natBeqReflKey : KKey := helperKey 0x16
def natBeqSoundKey : KKey := helperKey 0x17
def intLeBoolKey : KKey := helperKey 0x18
def intEqBoolKey : KKey := helperKey 0x19
def intEqReflKey : KKey := helperKey 0x1A
def intEqSoundKey : KKey := helperKey 0x1B
def listNatBeqKey : KKey := helperKey 0x1C
def listNatBeqReflKey : KKey := helperKey 0x1D
def listNatBeqSoundKey : KKey := helperKey 0x1E
def bleTransKey : KKey := helperKey 0x1F
def bleSuccFalseKey : KKey := helperKey 0x20

-- Certificate theorem keys for `.eqns` roles (`0x30..0x40`)
def decideExtCertKey : KKey := helperKey 0x30
def natDecEqCertKey : KKey := helperKey 0x31
def natDecLeCertKey : KKey := helperKey 0x32
def intSubNatNatGeCertKey : KKey := helperKey 0x33
def intSubNatNatLtCertKey : KKey := helperKey 0x34
def intPowEvenCertKey : KKey := helperKey 0x35
def intPowOddCertKey : KKey := helperKey 0x36
def stringDecEqCertKey : KKey := helperKey 0x37
def intDecEqOOCertKey : KKey := helperKey 0x38
def intDecEqNNCertKey : KKey := helperKey 0x39
def intDecLeOOCertKey : KKey := helperKey 0x3A
def intDecLeNNCertKey : KKey := helperKey 0x3B
def charUtf8Size1CertKey : KKey := helperKey 0x3C
def charUtf8Size2CertKey : KKey := helperKey 0x3D
def charUtf8Size3CertKey : KKey := helperKey 0x3E
def charUtf8Size4CertKey : KKey := helperKey 0x3F
def charUtf8Size5CertKey : KKey := helperKey 0x40

/-! ## Depth-indexed HOAS kernel-expression DSL -/

/-- A bound variable reference parameterized by the current binder depth. -/
abbrev BVar := Nat → KExpr

def lvl0 : KLevel := .zero
def lvl1 : KLevel := .succ .zero
def lvl2 : KLevel := .succ lvl1
def lvlU0 : KLevel := .param 0
def lvlU1 : KLevel := .param 1

def kProp : KExpr := .sort lvl0
def kType : KExpr := .sort lvl1

def bPi (pw : PropWhen) (d : Nat) (dom : KExpr) (body : BVar → Nat → KExpr) : KExpr :=
  .forallE dom (body (fun d' => .bvar (d' - 1 - d)) (d + 1)) { pw }

def bLm (pw : PropWhen) (d : Nat) (dom : KExpr) (body : BVar → Nat → KExpr) : KExpr :=
  .lam dom (body (fun d' => .bvar (d' - 1 - d)) (d + 1)) { pw }

def bPiT (d : Nat) (dom : KExpr) (body : BVar → Nat → KExpr) : KExpr := bPi .never d dom body
def bPiP (d : Nat) (dom : KExpr) (body : BVar → Nat → KExpr) : KExpr := bPi (.ifAllZero []) d dom body
def bPiU (u : LevelParam) (d : Nat) (dom : KExpr) (body : BVar → Nat → KExpr) : KExpr :=
  bPi (.ifAllZero [u]) d dom body

def bLmT (d : Nat) (dom : KExpr) (body : BVar → Nat → KExpr) : KExpr := bLm .never d dom body
def bLmP (d : Nat) (dom : KExpr) (body : BVar → Nat → KExpr) : KExpr := bLm (.ifAllZero []) d dom body
def bLmU (u : LevelParam) (d : Nat) (dom : KExpr) (body : BVar → Nat → KExpr) : KExpr :=
  bLm (.ifAllZero [u]) d dom body

def ap (f a : KExpr) : KExpr := .app f a
def ap2 (f a b : KExpr) : KExpr := .app (.app f a) b
def ap3 (f a b c : KExpr) : KExpr := .app (.app (.app f a) b) c
def apN (f : KExpr) (args : List KExpr) : KExpr := Expr.mkAppN f args

def kC (k : KKey) (us : List KLevel := []) : KExpr := .const k us
def kR (r : Role) (us : List KLevel := []) : KExpr := .const (.role r) us

def kNat : KExpr := kC natName
def kZero : KExpr := kC natZeroName
def kSucc (e : KExpr) : KExpr := ap (kC natSuccName) e
def kOne : KExpr := kSucc kZero
def kTwo : KExpr := kSucc kOne

def kBool : KExpr := kC boolName
def kFalse : KExpr := kC boolFalseName
def kTrue : KExpr := kC boolTrueName

def kFalseP : KExpr := kC falseName
def kNot (p : KExpr) : KExpr := ap (kR .notProp) p
def kDec (p : KExpr) : KExpr := ap (kR .decidable) p
def kIsFalse (p h : KExpr) : KExpr := ap2 (kR .decidableIsFalse) p h
def kIsTrue (p h : KExpr) : KExpr := ap2 (kR .decidableIsTrue) p h
def kDecide (p d : KExpr) : KExpr := ap2 (kR .decidableDecide) p d

def kInt : KExpr := kR .int
def kOfNat (n : KExpr) : KExpr := ap (kR .intOfNat) n
def kNegSucc (n : KExpr) : KExpr := ap (kR .intNegSucc) n

def kChar : KExpr := kC charName
def kStr : KExpr := kC stringName
def kList (u : KLevel) (α : KExpr) : KExpr := ap (kC listName [u]) α
def kNil (u : KLevel) (α : KExpr) : KExpr := ap (kC listNilName [u]) α
def kCons (u : KLevel) (α h t : KExpr) : KExpr := ap3 (kC listConsName [u]) α h t

def kPred (a : KExpr) : KExpr := ap (kC natPredName) a
def kAdd (a b : KExpr) : KExpr := ap2 (kC natAddName) a b
def kSub (a b : KExpr) : KExpr := ap2 (kC natSubName) a b
def kMul (a b : KExpr) : KExpr := ap2 (kC natMulName) a b
def kPow (a b : KExpr) : KExpr := ap2 (kC natPowName) a b
def kBeq (a b : KExpr) : KExpr := ap2 (kC natBeqName) a b
def kBle (a b : KExpr) : KExpr := ap2 (kC natBleName) a b
def kDiv (a b : KExpr) : KExpr := ap2 (kC natDivName) a b
def kMod (a b : KExpr) : KExpr := ap2 (kC natModName) a b

def kEq (u : KLevel) (α a b : KExpr) : KExpr := ap3 (kC eqName [u]) α a b
def kEqRefl (u : KLevel) (α a : KExpr) : KExpr := ap2 (kC eqReflName [u]) α a
def kEqRec (u1 u : KLevel) (α a mot refl b h : KExpr) : KExpr :=
  apN (kC eqRecName [u1, u]) [α, a, mot, refl, b, h]

def kEq1 (α a b : KExpr) : KExpr := kEq lvl1 α a b
def kRefl1 (α a : KExpr) : KExpr := kEqRefl lvl1 α a

def kNatRec (u : KLevel) (mot z s n : KExpr) : KExpr := apN (kC natRecName [u]) [mot, z, s, n]
def kBoolRec (u : KLevel) (mot f t b : KExpr) : KExpr := apN (kR .boolRec [u]) [mot, f, t, b]
def kIntRec (u : KLevel) (mot on ns x : KExpr) : KExpr := apN (kC intRecKey [u]) [mot, on, ns, x]
def kDecRec (u : KLevel) (p mot hf ht dec : KExpr) : KExpr := apN (kC decRecKey [u]) [p, mot, hf, ht, dec]
def kListRec (u1 u : KLevel) (α mot hn hc l : KExpr) : KExpr :=
  apN (kC listRecKey [u1, u]) [α, mot, hn, hc, l]
def kFalseRec (u : KLevel) (mot h : KExpr) : KExpr := ap2 (kC falseRecName [u]) mot h

/-- `if b then t else e : T` (with `T` independent of `b`, lifted under the motive binder). -/
def kBoolIf (T e t b : KExpr) : KExpr :=
  kBoolRec lvl1 (.lam kBool (T.liftLooseBVars 1 0) { pw := .never }) e t b

/-- Lifting-safe symmetry: `h : Eq.{u} α a b ⊢ Eq.{u} α b a`. -/
def kEqSymm (u : KLevel) (α a b h : KExpr) : KExpr :=
  let α1 := α.liftLooseBVars 1 0
  let a1 := a.liftLooseBVars 1 0
  let α2 := α.liftLooseBVars 2 0
  let a2 := a.liftLooseBVars 2 0
  let mot := .lam α (.lam (kEq u α1 a1 (.bvar 0)) (kEq u α2 (.bvar 1) a2) { pw := .never }) { pw := .never }
  kEqRec lvl0 u α a mot (kEqRefl u α a) b h

/-- Lifting-safe transitivity: `hab : Eq.{u} α a b`, `hbc : Eq.{u} α b c ⊢ Eq.{u} α a c`. -/
def kEqTrans (u : KLevel) (α a b c hab hbc : KExpr) : KExpr :=
  let α1 := α.liftLooseBVars 1 0
  let b1 := b.liftLooseBVars 1 0
  let α2 := α.liftLooseBVars 2 0
  let a2 := a.liftLooseBVars 2 0
  let mot := .lam α (.lam (kEq u α1 b1 (.bvar 0)) (kEq u α2 a2 (.bvar 1)) { pw := .never }) { pw := .never }
  kEqRec lvl0 u α b mot hab c hbc

/-- Lifting-safe `congrArg`: `f : α → β`, `h : Eq.{u} α a b ⊢ Eq.{v} β (f a) (f b)`. -/
def kEqCongrArg (u v : KLevel) (α β f a b h : KExpr) : KExpr :=
  let α1 := α.liftLooseBVars 1 0
  let a1 := a.liftLooseBVars 1 0
  let β2 := β.liftLooseBVars 2 0
  let f2 := f.liftLooseBVars 2 0
  let a2 := a.liftLooseBVars 2 0
  let mot := .lam α (.lam (kEq u α1 a1 (.bvar 0))
    (kEq v β2 (ap f2 a2) (ap f2 (.bvar 1))) { pw := .never }) { pw := .never }
  kEqRec lvl0 u α a mot (kEqRefl v β (ap f a)) b h

/-- Lifting-safe substitution along `h : Eq.{u} α a b`, where `pred` takes the `α` hole at depth `d + 1`. -/
def kEqSubst (d : Nat) (u : KLevel) (α a b h pa : KExpr) (pred : BVar → Nat → KExpr) : KExpr :=
  let mot := bLmT d α fun x d =>
    bLmT d (kEq u (α.liftLooseBVars 1 0) (a.liftLooseBVars 1 0) (x d)) fun _ d => pred x d
  kEqRec lvl0 u α a mot pa b h

/-- Derive any proposition `target` from `h : Eq.{1} Bool true false` (uses only `Eq` and `Bool`). -/
def kBoolTF (target h : KExpr) : KExpr :=
  let t2 := target.liftLooseBVars 2 0
  let mot := .lam kBool (.lam (kEq1 kBool kTrue (.bvar 0))
    (kBoolRec lvl1 (.lam kBool kProp { pw := .never }) t2 (kEq1 kBool kTrue kTrue) (.bvar 1))
    { pw := .never }) { pw := .never }
  kEqRec lvl0 lvl1 kBool kTrue mot (kRefl1 kBool kTrue) kFalse h

/-- Derive any proposition `target` from `h : Eq.{1} Bool false true` (uses only `Eq` and `Bool`). -/
def kBoolFT (target h : KExpr) : KExpr :=
  let t2 := target.liftLooseBVars 2 0
  let mot := .lam kBool (.lam (kEq1 kBool kFalse (.bvar 0))
    (kBoolRec lvl1 (.lam kBool kProp { pw := .never }) (kEq1 kBool kFalse kFalse) t2 (.bvar 1))
    { pw := .never }) { pw := .never }
  kEqRec lvl0 lvl1 kBool kFalse mot (kRefl1 kBool kFalse) kTrue h

/-! ## Native direct-inductive block builder and exact post-install predictor -/

/-- Specification of a direct non-indexed native inductive block (0 indices). -/
structure NativeSpec where
  cvT : ConstantVal .anon
  nP : Nat
  ctors : List (ConstantVal .anon × Nat)
  recName : KKey
  elim : LevelParam
  large : Bool
  resSort : Level
  fieldSorts : List (List Level)

def NativeSpec.kinds (s : NativeSpec) : List (List Ix.Kernel.RecFieldKind) :=
  s.ctors.map fun c => (Ix.Kernel.recCtorKindsFO s.cvT.name s.cvT.levelParams s.nP 0 c).getD []

def NativeSpec.recLps (s : NativeSpec) : List LevelParam :=
  if s.large then s.elim :: s.cvT.levelParams else s.cvT.levelParams

def NativeSpec.recTy (s : NativeSpec) : KExpr :=
  let ctors4 := nativeCtors4 s.ctors s.kinds
  (structRecTyR s.cvT.name s.cvT.levelParams s.elim s.large s.nP 0 s.cvT.type ctors4).getD default

def NativeSpec.rhss (s : NativeSpec) : List KExpr :=
  let ctors4 := nativeCtors4 s.ctors s.kinds
  let rlvls := s.recLps.map Level.param
  (List.range s.ctors.length).map fun j =>
    (structRecRhsR s.cvT.name s.cvT.levelParams s.elim s.large s.nP 0 s.cvT.type ctors4
      s.recName rlvls j).getD default

/-- Build the `.indDecl` declaration for a `NativeSpec`. -/
def NativeSpec.toDecl (s : NativeSpec) : Declaration .anon :=
  let rP := s.nP + 1 + s.ctors.length
  let rawRules : List (RecRule .anon) :=
    (s.ctors.zip s.rhss).map fun (c, rhs) =>
      { ctor := c.1.name, nfields := c.2, ctorParams := 0, fire := .inert, rhs := rhs }
  let block : List (ConstantInfo .anon) :=
    .indInfo s.cvT {} ::
    s.ctors.map (fun c => .ctorInfo c.1 s.nP c.2) ++
    [.recInfo ⟨s.recName, s.recLps, s.recTy⟩ rP rP rawRules]
  .indDecl block s.nP

/-- Pure post-install environment predictor for a pre-annotated `NativeSpec`
(mirrors `checkNativeTail` without running typechecking). -/
def NativeSpec.installInto (s : NativeSpec) (env : Env .anon) : Env .anon :=
  let kinds := s.kinds
  let isRec := Ix.Kernel.nativeIsRec kinds
  let isProp := Ix.Kernel.Level.isZero s.resSort
  let caps : IndCaps .anon :=
    Ix.Kernel.nativeCapsAt
      { cvT := s.cvT, ctors := s.ctors, nP := s.nP, nIdx := 0,
        cvR := ⟨s.recName, s.recLps, .sort lvl0⟩,
        elim := s.elim, resSort := s.resSort, rhss := [],
        large := s.large, isProp := isProp } isRec
  let env1 : Env .anon := ⟨.indInfo s.cvT caps :: env.consts⟩
  let env2 : Env .anon := Ix.Kernel.consSumCtors s.nP s.ctors env1
  let mI := s.nP + 1 + s.ctors.length
  let rP := mI
  let ctors4 := nativeCtors4 s.ctors kinds
  let recTy := (structRecTyR s.cvT.name s.cvT.levelParams s.elim s.large s.nP 0
    s.cvT.type ctors4).getD default
  let cvRa : ConstantVal .anon := ⟨s.recName, s.recLps, recTy⟩
  let rlvls := s.recLps.map Level.param
  let rhss := (List.range s.ctors.length).map fun j =>
    (structRecRhsR s.cvT.name s.cvT.levelParams s.elim s.large s.nP 0
      s.cvT.type ctors4 s.recName rlvls j).getD default
  let rules := Ix.Kernel.sumRules env2.find? s.recName s.nP mI rP recTy s.ctors rhss
  let env3 : Env .anon := ⟨.recInfo cvRa mI rP rules :: env2.consts⟩
  match s.ctors, s.fieldSorts with
  | [(c, nF)], [sorts] =>
    match Ix.Kernel.structProjBodies s.cvT.name s.nP nF c.type with
    | some bodies =>
      let guards := Ix.Kernel.structProjGuardsFO c.type s.nP nF sorts
      ⟨.projInfo ⟨s.cvT.name, s.cvT.levelParams, s.nP, c.name, nF, s.resSort, bodies, guards, 1⟩ :: env3.consts⟩
    | none => env3
  | _, _ => env3

/-- Exact type of a role from `roleTypeExact`. -/
def exactRoleTy (r : Role) : KExpr := (roleTypeExact r).getD default

/-- Exact closed equality statement of equation `idx` of role `r`. -/
def exactEqnStmt (r : Role) (idx : Nat) : KExpr :=
  match (eqnsOfRole r)[idx]? with
  | some e => eqnsStmtExact e
  | none => default

/-! ## Native inductive specifications (7 direct blocks) -/

def boolSpec : NativeSpec where
  cvT := ⟨boolName, [], kType⟩
  nP := 0
  ctors := [(⟨boolFalseName, [], kBool⟩, 0), (⟨boolTrueName, [], kBool⟩, 0)]
  recName := .role .boolRec
  elim := 0
  large := true
  resSort := lvl1
  fieldSorts := [[], []]

def andSpec : NativeSpec where
  cvT := ⟨andName, [], bPiT 0 kProp fun _ d => bPiT d kProp fun _ _ => kProp⟩
  nP := 2
  ctors := [(⟨andIntroName, [],
    bPiP 0 kProp fun a d => bPiP d kProp fun b d =>
      bPiP d (a d) fun _ d => bPiP d (b d) fun _ d =>
        ap2 (kC andName) (a d) (b d)⟩, 2)]
  recName := .role .andRec
  elim := 0
  large := true
  resSort := lvl0
  fieldSorts := [[lvl0, lvl0]]

def iffSpec : NativeSpec where
  cvT := ⟨iffName, [], bPiT 0 kProp fun _ d => bPiT d kProp fun _ _ => kProp⟩
  nP := 2
  ctors := [(⟨iffIntroName, [],
    bPiP 0 kProp fun a d => bPiP d kProp fun b d =>
      bPiP d (bPiP d (a d) fun _ d => b d) fun _ d =>
        bPiP d (bPiP d (b d) fun _ d => a d) fun _ d =>
          ap2 (kC iffName) (a d) (b d)⟩, 2)]
  recName := iffRecName
  elim := 0
  large := true
  resSort := lvl0
  fieldSorts := [[.imax lvl0 lvl0, .imax lvl0 lvl0]]

def nonemptySpec : NativeSpec where
  cvT := ⟨nonemptyName, [0], bPiT 0 (.sort lvlU0) fun _ _ => kProp⟩
  nP := 1
  ctors := [(⟨nonemptyIntroName, [0],
    bPiP 0 (.sort lvlU0) fun α d => bPiP d (α d) fun _ d =>
      ap (kC nonemptyName [lvlU0]) (α d)⟩, 1)]
  recName := nonemptyRecName
  elim := 0
  large := false
  resSort := lvl0
  fieldSorts := [[lvlU0]]

def decidableSpec : NativeSpec where
  cvT := ⟨.role .decidable, [], exactRoleTy .decidable⟩
  nP := 1
  ctors :=
    [(⟨.role .decidableIsFalse, [], exactRoleTy .decidableIsFalse⟩, 1),
     (⟨.role .decidableIsTrue, [], exactRoleTy .decidableIsTrue⟩, 1)]
  recName := decRecKey
  elim := 0
  large := true
  resSort := lvl1
  fieldSorts := [[lvl0], [lvl0]]

def intSpec : NativeSpec where
  cvT := ⟨.role .int, [], exactRoleTy .int⟩
  nP := 0
  ctors :=
    [(⟨.role .intOfNat, [], exactRoleTy .intOfNat⟩, 1),
     (⟨.role .intNegSucc, [], exactRoleTy .intNegSucc⟩, 1)]
  recName := intRecKey
  elim := 0
  large := true
  resSort := lvl1
  fieldSorts := [[lvl1], [lvl1]]

def listSpec : NativeSpec where
  cvT := ⟨listName, [0], bPiT 0 (.sort (.succ lvlU0)) fun _ _ => .sort (.succ lvlU0)⟩
  nP := 1
  ctors :=
    [(⟨listNilName, [0], bPiT 0 (.sort (.succ lvlU0)) fun α d => kList lvlU0 (α d)⟩, 0),
     (⟨listConsName, [0],
       bPiT 0 (.sort (.succ lvlU0)) fun α d => bPiT d (α d) fun _ d =>
         bPiT d (kList lvlU0 (α d)) fun _ d => kList lvlU0 (α d)⟩, 2)]
  recName := listRecKey
  elim := 1
  large := true
  resSort := .succ lvlU0
  fieldSorts := [[], [.succ lvlU0, .succ lvlU0]]

/-! ## Chunk 1a: Basis blocks, core Prop/Bool inductives, standard & inert axioms -/

def trueDefn : Declaration .anon :=
  .defnDecl ⟨trueName, [], kProp⟩
    (bPiP 0 kProp fun p d => bPiP d (p d) fun _ d => p d) .abbrev

def trueIntroDefn : Declaration .anon :=
  .defnDecl ⟨trueIntroName, [], kC trueName⟩
    (bLmP 0 kProp fun p d => bLmP d (p d) fun h d => h d) .abbrev

def sorryAxDecl : Declaration .anon :=
  .axiomDecl ⟨.role .sorryAx, [0],
    bPiU 0 0 (.sort lvlU0) fun α d => bPiU 0 d kBool fun _ d => α d⟩

def trustCompilerDecl : Declaration .anon :=
  .axiomDecl ⟨.role .trustCompiler, [], trustCompilerSpecTy⟩

def reduceBoolDecl : Declaration .anon :=
  .opaqueDecl ⟨.role .reduceBool, [], reduceBoolSpecTy⟩ (bLmT 0 kBool fun b d => b d)

def reduceNatDecl : Declaration .anon :=
  .opaqueDecl ⟨.role .reduceNat, [], reduceNatSpecTy⟩ (bLmT 0 kNat fun n d => n d)

def ofReduceBoolDecl : Declaration .anon :=
  .axiomDecl ⟨.role .ofReduceBool, [], ofReduceBoolSpecTy⟩

def ofReduceNatDecl : Declaration .anon :=
  .axiomDecl ⟨.role .ofReduceNat, [], ofReduceNatSpecTy⟩

def chunk1a : List (Declaration .anon) :=
  [.basisDecl .eqK, .basisDecl .natK, .basisDecl .punitK, .basisDecl .emptyK,
   .basisDecl .falseK, .basisDecl .quotK,
   boolSpec.toDecl, trueDefn, trueIntroDefn,
   andSpec.toDecl, iffSpec.toDecl, nonemptySpec.toDecl,
   .axiomDecl propextA, .axiomDecl choiceA,
   sorryAxDecl, trustCompilerDecl, reduceBoolDecl, reduceNatDecl,
   ofReduceBoolDecl, ofReduceNatDecl]

/-! ## Chunk 1b: `Not`, `Decidable`, `Int`, `List`, literal-support & type-only anchors -/

def notDefn : Declaration .anon :=
  .defnDecl ⟨.role .notProp, [], exactRoleTy .notProp⟩
    (bLmT 0 kProp fun p d => bPiP d (p d) fun _ _ => kFalseP) .abbrev

def charDefn : Declaration .anon :=
  .defnDecl ⟨charName, [], kType⟩ kNat .abbrev

def charOfNatDefn : Declaration .anon :=
  .defnDecl ⟨charOfNatName, [], bPiT 0 kNat fun _ _ => kChar⟩
    (bLmT 0 kNat fun n d => n d) .abbrev

def stringDefn : Declaration .anon :=
  .defnDecl ⟨stringName, [], kType⟩ (kList lvl0 kChar) .abbrev

def stringOfListDefn : Declaration .anon :=
  .defnDecl ⟨stringOfListName, [], bPiT 0 (kList lvl0 kChar) fun _ _ => kStr⟩
    (bLmT 0 (kList lvl0 kChar) fun l d => l d) .abbrev

def byteArrayDefn : Declaration .anon :=
  .defnDecl ⟨.role .byteArray, [], exactRoleTy .byteArray⟩
    (kC punitName [lvl1]) .abbrev

def byteArrayEmptyDefn : Declaration .anon :=
  .defnDecl ⟨.role .byteArrayEmpty, [], exactRoleTy .byteArrayEmpty⟩
    (kC punitUnitName [lvl1]) .abbrev

def bitVecDefn : Declaration .anon :=
  .defnDecl ⟨.role .bitVec, [], exactRoleTy .bitVec⟩
    (bLmT 0 kNat fun _ _ => kNat) .abbrev

def chunk1b : List (Declaration .anon) :=
  [notDefn, decidableSpec.toDecl, intSpec.toDecl, listSpec.toDecl,
   charDefn, charOfNatDefn, stringDefn, stringOfListDefn,
   byteArrayDefn, byteArrayEmptyDefn, bitVecDefn]

/-! ## Chunk 2: The 7 structural `Nat` operations and `Nat.le` -/

def natUnTy : KExpr := bPiT 0 kNat fun _ _ => kNat
def natBinTy : KExpr := bPiT 0 kNat fun _ d => bPiT d kNat fun _ _ => kNat
def natCmpTy : KExpr := bPiT 0 kNat fun _ d => bPiT d kNat fun _ _ => kBool

def natPredDefn : Declaration .anon :=
  .defnDecl ⟨natPredName, [], natUnTy⟩
    (bLmT 0 kNat fun n d =>
      kNatRec lvl1 (bLmT d kNat fun _ _ => kNat) kZero
        (bLmT d kNat fun k d => bLmT d kNat fun _ d => k d) (n d)) .abbrev

def natAddDefn : Declaration .anon :=
  .defnDecl ⟨natAddName, [], natBinTy⟩
    (bLmT 0 kNat fun x d => bLmT d kNat fun y d =>
      kNatRec lvl1 (bLmT d kNat fun _ _ => kNat) (x d)
        (bLmT d kNat fun _ d => bLmT d kNat fun ih d => kSucc (ih d)) (y d)) .abbrev

def natSubDefn : Declaration .anon :=
  .defnDecl ⟨natSubName, [], natBinTy⟩
    (bLmT 0 kNat fun x d => bLmT d kNat fun y d =>
      kNatRec lvl1 (bLmT d kNat fun _ _ => kNat) (x d)
        (bLmT d kNat fun _ d => bLmT d kNat fun ih d => kPred (ih d)) (y d)) .abbrev

def natMulDefn : Declaration .anon :=
  .defnDecl ⟨natMulName, [], natBinTy⟩
    (bLmT 0 kNat fun x d => bLmT d kNat fun y d =>
      kNatRec lvl1 (bLmT d kNat fun _ _ => kNat) kZero
        (bLmT d kNat fun _ d => bLmT d kNat fun ih d => kAdd (ih d) (x d)) (y d)) .abbrev

def natPowDefn : Declaration .anon :=
  .defnDecl ⟨natPowName, [], natBinTy⟩
    (bLmT 0 kNat fun x d => bLmT d kNat fun y d =>
      kNatRec lvl1 (bLmT d kNat fun _ _ => kNat) kOne
        (bLmT d kNat fun _ d => bLmT d kNat fun ih d => kMul (ih d) (x d)) (y d)) .abbrev

def natBeqDefn : Declaration .anon :=
  .defnDecl ⟨natBeqName, [], natCmpTy⟩
    (bLmT 0 kNat fun x d =>
      kNatRec lvl1 (bLmT d kNat fun _ d => bPiT d kNat fun _ _ => kBool)
        (bLmT d kNat fun y d =>
          kNatRec lvl1 (bLmT d kNat fun _ _ => kBool) kTrue
            (bLmT d kNat fun _ d => bLmT d kBool fun _ _ => kFalse) (y d))
        (bLmT d kNat fun _ d => bLmT d (bPiT d kNat fun _ _ => kBool) fun ih d =>
          bLmT d kNat fun y d =>
            kNatRec lvl1 (bLmT d kNat fun _ _ => kBool) kFalse
              (bLmT d kNat fun y' d => bLmT d kBool fun _ d => ap (ih d) (y' d)) (y d))
        (x d)) .abbrev

def natBleDefn : Declaration .anon :=
  .defnDecl ⟨natBleName, [], natCmpTy⟩
    (bLmT 0 kNat fun x d =>
      kNatRec lvl1 (bLmT d kNat fun _ d => bPiT d kNat fun _ _ => kBool)
        (bLmT d kNat fun _ _ => kTrue)
        (bLmT d kNat fun _ d => bLmT d (bPiT d kNat fun _ _ => kBool) fun ih d =>
          bLmT d kNat fun y d =>
            kNatRec lvl1 (bLmT d kNat fun _ _ => kBool) kFalse
              (bLmT d kNat fun y' d => bLmT d kBool fun _ d => ap (ih d) (y' d)) (y d))
        (x d)) .abbrev

def natLeDefn : Declaration .anon :=
  .defnDecl ⟨.role .natLe, [], exactRoleTy .natLe⟩
    (bLmT 0 kNat fun x d => bLmT d kNat fun y d => kEq1 kBool (kBle (x d) (y d)) kTrue)
    .abbrev

def chunk2 : List (Declaration .anon) :=
  [natPredDefn, natAddDefn, natSubDefn, natMulDefn, natPowDefn, natBeqDefn, natBleDefn, natLeDefn]

/-! ## Shared self-contained `Nat.ble` proof builders (zero extra constants, `evidenceLocal`-clean) -/

/-- `∀ n, ble n n = true`. -/
def bleReflTy : KExpr := bPiP 0 kNat fun n d => kEq1 kBool (kBle (n d) (n d)) kTrue

def bleReflProof : KExpr :=
  bLmP 0 kNat fun n d =>
    kNatRec lvl0 (bLmT d kNat fun n d => kEq1 kBool (kBle (n d) (n d)) kTrue)
      (kRefl1 kBool kTrue)
      (bLmP d kNat fun k d => bLmP d (kEq1 kBool (kBle (k d) (k d)) kTrue) fun ih d => ih d)
      (n d)

/-- `∀ a b c, ble a b = true → ble b c = true → ble a c = true`. -/
def bleTransTy : KExpr :=
  bPiP 0 kNat fun a d => bPiP d kNat fun b d => bPiP d kNat fun c d =>
    bPiP d (kEq1 kBool (kBle (a d) (b d)) kTrue) fun _ d =>
      bPiP d (kEq1 kBool (kBle (b d) (c d)) kTrue) fun _ d =>
        kEq1 kBool (kBle (a d) (c d)) kTrue

def bleTransProof : KExpr :=
  bLmP 0 kNat fun a d =>
    kNatRec lvl0
      (bLmT d kNat fun a d => bPiP d kNat fun b d => bPiP d kNat fun c d =>
        bPiP d (kEq1 kBool (kBle (a d) (b d)) kTrue) fun _ d =>
          bPiP d (kEq1 kBool (kBle (b d) (c d)) kTrue) fun _ d =>
            kEq1 kBool (kBle (a d) (c d)) kTrue)
      (bLmP d kNat fun b d => bLmP d kNat fun c d =>
        bLmP d (kEq1 kBool (kBle kZero (b d)) kTrue) fun _ d =>
          bLmP d (kEq1 kBool (kBle (b d) (c d)) kTrue) fun _ _ => kRefl1 kBool kTrue)
      (bLmP d kNat fun a' d =>
        bLmP d (bPiP d kNat fun b d => bPiP d kNat fun c d =>
          bPiP d (kEq1 kBool (kBle (a' d) (b d)) kTrue) fun _ d =>
            bPiP d (kEq1 kBool (kBle (b d) (c d)) kTrue) fun _ d =>
              kEq1 kBool (kBle (a' d) (c d)) kTrue) fun ih d =>
        bLmP d kNat fun b d =>
          kNatRec lvl0
            (bLmT d kNat fun b d => bPiP d kNat fun c d =>
              bPiP d (kEq1 kBool (kBle (kSucc (a' d)) (b d)) kTrue) fun _ d =>
                bPiP d (kEq1 kBool (kBle (b d) (c d)) kTrue) fun _ d =>
                  kEq1 kBool (kBle (kSucc (a' d)) (c d)) kTrue)
            (bLmP d kNat fun c d =>
              bLmP d (kEq1 kBool (kBle (kSucc (a' d)) kZero) kTrue) fun h1 d =>
                bLmP d (kEq1 kBool (kBle kZero (c d)) kTrue) fun _ d =>
                  kBoolFT (kEq1 kBool (kBle (kSucc (a' d)) (c d)) kTrue) (h1 d))
            (bLmP d kNat fun b' d => bLmP d (bPiP d kNat fun c d =>
              bPiP d (kEq1 kBool (kBle (kSucc (a' d)) (b' d)) kTrue) fun _ d =>
                bPiP d (kEq1 kBool (kBle (b' d) (c d)) kTrue) fun _ d =>
                  kEq1 kBool (kBle (kSucc (a' d)) (c d)) kTrue) fun _ d =>
              bLmP d kNat fun c d =>
                kNatRec lvl0
                  (bLmT d kNat fun c d =>
                    bPiP d (kEq1 kBool (kBle (kSucc (a' d)) (kSucc (b' d))) kTrue) fun _ d =>
                      bPiP d (kEq1 kBool (kBle (kSucc (b' d)) (c d)) kTrue) fun _ d =>
                        kEq1 kBool (kBle (kSucc (a' d)) (c d)) kTrue)
                  (bLmP d (kEq1 kBool (kBle (kSucc (a' d)) (kSucc (b' d))) kTrue) fun _ d =>
                    bLmP d (kEq1 kBool (kBle (kSucc (b' d)) kZero) kTrue) fun h2 d =>
                      kBoolFT (kEq1 kBool (kBle (kSucc (a' d)) kZero) kTrue) (h2 d))
                  (bLmP d kNat fun c' d => bLmP d (bPiP d (kEq1 kBool (kBle (kSucc (a' d)) (kSucc (b' d))) kTrue) fun _ d =>
                    bPiP d (kEq1 kBool (kBle (kSucc (b' d)) (c' d)) kTrue) fun _ d =>
                      kEq1 kBool (kBle (kSucc (a' d)) (c' d)) kTrue) fun _ d =>
                    bLmP d (kEq1 kBool (kBle (kSucc (a' d)) (kSucc (b' d))) kTrue) fun h1 d =>
                      bLmP d (kEq1 kBool (kBle (kSucc (b' d)) (kSucc (c' d))) kTrue) fun h2 d =>
                        apN (ih d) [b' d, c' d, h1 d, h2 d])
                  (c d))
            (b d))
      (a d)

/-- `∀ n, ble n (succ n) = true`. -/
def bleSuccSelfTy : KExpr := bPiP 0 kNat fun n d => kEq1 kBool (kBle (n d) (kSucc (n d))) kTrue

def bleSuccSelfProof : KExpr :=
  bLmP 0 kNat fun n d =>
    kNatRec lvl0 (bLmT d kNat fun n d => kEq1 kBool (kBle (n d) (kSucc (n d))) kTrue)
      (kRefl1 kBool kTrue)
      (bLmP d kNat fun k d => bLmP d (kEq1 kBool (kBle (k d) (kSucc (k d))) kTrue) fun ih d => ih d)
      (n d)

/-- `∀ n, ble (pred n) n = true`. -/
def blePredSelfProof (bleSuccSelf : BVar) (d : Nat) : KExpr :=
  bLmP d kNat fun n d =>
    kNatRec lvl0 (bLmT d kNat fun n d => kEq1 kBool (kBle (kPred (n d)) (n d)) kTrue)
      (kRefl1 kBool kTrue)
      (bLmP d kNat fun k d => bLmP d (kEq1 kBool (kBle (kPred (k d)) (k d)) kTrue) fun _ d =>
        ap (bleSuccSelf d) (k d))
      (n d)

/-- `∀ x y, ble (sub x y) x = true`. -/
def bleSubSelfTy : KExpr :=
  bPiP 0 kNat fun x d => bPiP d kNat fun y d => kEq1 kBool (kBle (kSub (x d) (y d)) (x d)) kTrue

def bleSubSelfProof (bleRefl bleTrans bleSuccSelf : BVar) (d : Nat) : KExpr :=
  bLmP d kNat fun x d => bLmP d kNat fun y d =>
    kNatRec lvl0 (bLmT d kNat fun y d => kEq1 kBool (kBle (kSub (x d) (y d)) (x d)) kTrue)
      (ap (bleRefl d) (x d))
      (bLmP d kNat fun y' d =>
        bLmP d (kEq1 kBool (kBle (kSub (x d) (y' d)) (x d)) kTrue) fun ih d =>
          apN (bleTrans d)
            [kPred (kSub (x d) (y' d)), kSub (x d) (y' d), x d,
             ap (blePredSelfProof bleSuccSelf d) (kSub (x d) (y' d)), ih d])
      (y d)

/-- `∀ a f, ble a (succ f) = true → ble (pred a) f = true`. -/
def blePredSuccProof (d : Nat) : KExpr :=
  bLmP d kNat fun a d =>
    kNatRec lvl0
      (bLmT d kNat fun a d => bPiP d kNat fun f d =>
        bPiP d (kEq1 kBool (kBle (a d) (kSucc (f d))) kTrue) fun _ d =>
          kEq1 kBool (kBle (kPred (a d)) (f d)) kTrue)
      (bLmP d kNat fun f d =>
        bLmP d (kEq1 kBool (kBle kZero (kSucc (f d))) kTrue) fun _ _ => kRefl1 kBool kTrue)
      (bLmP d kNat fun a' d =>
        bLmP d (bPiP d kNat fun f d =>
          bPiP d (kEq1 kBool (kBle (a' d) (kSucc (f d))) kTrue) fun _ d =>
            kEq1 kBool (kBle (kPred (a' d)) (f d)) kTrue) fun _ d =>
          bLmP d kNat fun f d =>
            bLmP d (kEq1 kBool (kBle (kSucc (a' d)) (kSucc (f d))) kTrue) fun h d => h d)
      (a d)

/-- `∀ x y f, ble 1 y = true → ble x (succ f) = true → ble (sub x y) f = true`. -/
def bleSubOfGe1Ty : KExpr :=
  bPiP 0 kNat fun x d => bPiP d kNat fun y d => bPiP d kNat fun f d =>
    bPiP d (kEq1 kBool (kBle kOne (y d)) kTrue) fun _ d =>
      bPiP d (kEq1 kBool (kBle (x d) (kSucc (f d))) kTrue) fun _ d =>
        kEq1 kBool (kBle (kSub (x d) (y d)) (f d)) kTrue

def bleSubOfGe1Proof (bleTrans bleSubSelf : BVar) (d : Nat) : KExpr :=
  bLmP d kNat fun x d => bLmP d kNat fun y d =>
    kNatRec lvl0
      (bLmT d kNat fun y d => bPiP d kNat fun f d =>
        bPiP d (kEq1 kBool (kBle kOne (y d)) kTrue) fun _ d =>
          bPiP d (kEq1 kBool (kBle (x d) (kSucc (f d))) kTrue) fun _ d =>
            kEq1 kBool (kBle (kSub (x d) (y d)) (f d)) kTrue)
      (bLmP d kNat fun f d =>
        bLmP d (kEq1 kBool (kBle kOne kZero) kTrue) fun h1y d =>
          bLmP d (kEq1 kBool (kBle (x d) (kSucc (f d))) kTrue) fun _ d =>
            kBoolFT (kEq1 kBool (kBle (kSub (x d) kZero) (f d)) kTrue) (h1y d))
      (bLmP d kNat fun y' d =>
        bLmP d (bPiP d kNat fun f d =>
          bPiP d (kEq1 kBool (kBle kOne (y' d)) kTrue) fun _ d =>
            bPiP d (kEq1 kBool (kBle (x d) (kSucc (f d))) kTrue) fun _ d =>
              kEq1 kBool (kBle (kSub (x d) (y' d)) (f d)) kTrue) fun _ d =>
          bLmP d kNat fun f d =>
            bLmP d (kEq1 kBool (kBle kOne (kSucc (y' d))) kTrue) fun _ d =>
              bLmP d (kEq1 kBool (kBle (x d) (kSucc (f d))) kTrue) fun hxf d =>
                apN (blePredSuccProof d)
                  [kSub (x d) (y' d), f d,
                   apN (bleTrans d)
                     [kSub (x d) (y' d), x d, kSucc (f d),
                      ap2 (bleSubSelf d) (x d) (y' d), hxf d]])
      (y d)

/-- `∀ y, ble 1 y = true → ble y 0 = false`. -/
def bleZeroFalseProof (d : Nat) : KExpr :=
  bLmP d kNat fun y d =>
    kNatRec lvl0
      (bLmT d kNat fun y d =>
        bPiP d (kEq1 kBool (kBle kOne (y d)) kTrue) fun _ d =>
          kEq1 kBool (kBle (y d) kZero) kFalse)
      (bLmP d (kEq1 kBool (kBle kOne kZero) kTrue) fun h d =>
        kBoolFT (kEq1 kBool (kBle kZero kZero) kFalse) (h d))
      (bLmP d kNat fun y' d =>
        bLmP d (bPiP d (kEq1 kBool (kBle kOne (y' d)) kTrue) fun _ d =>
          kEq1 kBool (kBle (y' d) kZero) kFalse) fun _ d =>
          bLmP d (kEq1 kBool (kBle kOne (kSucc (y' d))) kTrue) fun _ _ => kRefl1 kBool kFalse)
      (y d)

/-- `∀ a b, ble a b = true → ble (succ b) a = false`. -/
def bleSuccFalseTy : KExpr :=
  bPiP 0 kNat fun a d => bPiP d kNat fun b d =>
    bPiP d (kEq1 kBool (kBle (a d) (b d)) kTrue) fun _ d =>
      kEq1 kBool (kBle (kSucc (b d)) (a d)) kFalse

def bleSuccFalseProof : KExpr :=
  bLmP 0 kNat fun a d =>
    kNatRec lvl0
      (bLmT d kNat fun a d => bPiP d kNat fun b d =>
        bPiP d (kEq1 kBool (kBle (a d) (b d)) kTrue) fun _ d =>
          kEq1 kBool (kBle (kSucc (b d)) (a d)) kFalse)
      (bLmP d kNat fun b d =>
        bLmP d (kEq1 kBool (kBle kZero (b d)) kTrue) fun _ _ => kRefl1 kBool kFalse)
      (bLmP d kNat fun a' d =>
        bLmP d (bPiP d kNat fun b d =>
          bPiP d (kEq1 kBool (kBle (a' d) (b d)) kTrue) fun _ d =>
            kEq1 kBool (kBle (kSucc (b d)) (a' d)) kFalse) fun ih d =>
          bLmP d kNat fun b d =>
            kNatRec lvl0
              (bLmT d kNat fun b d =>
                bPiP d (kEq1 kBool (kBle (kSucc (a' d)) (b d)) kTrue) fun _ d =>
                  kEq1 kBool (kBle (kSucc (b d)) (kSucc (a' d))) kFalse)
              (bLmP d (kEq1 kBool (kBle (kSucc (a' d)) kZero) kTrue) fun h d =>
                kBoolFT (kEq1 kBool (kBle kOne (kSucc (a' d))) kFalse) (h d))
              (bLmP d kNat fun b' d =>
                bLmP d (bPiP d (kEq1 kBool (kBle (kSucc (a' d)) (b' d)) kTrue) fun _ d =>
                  kEq1 kBool (kBle (kSucc (b' d)) (kSucc (a' d))) kFalse) fun _ d =>
                  bLmP d (kEq1 kBool (kBle (kSucc (a' d)) (kSucc (b' d))) kTrue) fun h d =>
                    ap2 (ih d) (b' d) (h d))
              (b d))
      (a d)

/-- `∀ k y, ble (succ k) y = false → ble y k = true`. -/
def bleOfSuccFalseProof (d : Nat) : KExpr :=
  bLmP d kNat fun k d =>
    kNatRec lvl0
      (bLmT d kNat fun k d => bPiP d kNat fun y d =>
        bPiP d (kEq1 kBool (kBle (kSucc (k d)) (y d)) kFalse) fun _ d =>
          kEq1 kBool (kBle (y d) (k d)) kTrue)
      (bLmP d kNat fun y d =>
        kNatRec lvl0
          (bLmT d kNat fun y d =>
            bPiP d (kEq1 kBool (kBle kOne (y d)) kFalse) fun _ d =>
              kEq1 kBool (kBle (y d) kZero) kTrue)
          (bLmP d (kEq1 kBool (kBle kOne kZero) kFalse) fun _ _ => kRefl1 kBool kTrue)
          (bLmP d kNat fun y' d =>
            bLmP d (bPiP d (kEq1 kBool (kBle kOne (y' d)) kFalse) fun _ d =>
              kEq1 kBool (kBle (y' d) kZero) kTrue) fun _ d =>
              bLmP d (kEq1 kBool (kBle kOne (kSucc (y' d))) kFalse) fun h d =>
                kBoolTF (kEq1 kBool (kBle (kSucc (y' d)) kZero) kTrue) (h d))
          (y d))
      (bLmP d kNat fun k' d =>
        bLmP d (bPiP d kNat fun y d =>
          bPiP d (kEq1 kBool (kBle (kSucc (k' d)) (y d)) kFalse) fun _ d =>
            kEq1 kBool (kBle (y d) (k' d)) kTrue) fun ih d =>
          bLmP d kNat fun y d =>
            kNatRec lvl0
              (bLmT d kNat fun y d =>
                bPiP d (kEq1 kBool (kBle (kSucc (kSucc (k' d))) (y d)) kFalse) fun _ d =>
                  kEq1 kBool (kBle (y d) (kSucc (k' d))) kTrue)
              (bLmP d (kEq1 kBool (kBle (kSucc (kSucc (k' d))) kZero) kFalse) fun _ _ =>
                kRefl1 kBool kTrue)
              (bLmP d kNat fun y' d =>
                bLmP d (bPiP d (kEq1 kBool (kBle (kSucc (kSucc (k' d))) (y' d)) kFalse) fun _ d =>
                  kEq1 kBool (kBle (y' d) (kSucc (k' d))) kTrue) fun _ d =>
                  bLmP d (kEq1 kBool (kBle (kSucc (kSucc (k' d))) (kSucc (y' d))) kFalse) fun h d =>
                    ap2 (ih d) (y' d) (h d))
              (y d))
      (k d)

/-! ## Chunk 3: `Nat.div`, `Nat.mod`, and `BitVec.ofNat` -/

def natTernTy : KExpr := bPiT 0 kNat fun _ d => bPiT d kNat fun _ d => bPiT d kNat fun _ _ => kNat

def divFuelDefn : Declaration .anon :=
  .defnDecl ⟨divFuelKey, [], natTernTy⟩
    (bLmT 0 kNat fun f d =>
      kNatRec lvl1 (bLmT d kNat fun _ _ => natBinTy)
        (bLmT d kNat fun _ d => bLmT d kNat fun _ _ => kZero)
        (bLmT d kNat fun _ d => bLmT d natBinTy fun ih d =>
          bLmT d kNat fun x d => bLmT d kNat fun y d =>
            kBoolIf kNat kZero
              (kBoolIf kNat kZero (kSucc (ap2 (ih d) (kSub (x d) (y d)) (y d))) (kBle kOne (y d)))
              (kBle (y d) (x d)))
        (f d)) .abbrev

def kDivFuel (f x y : KExpr) : KExpr := ap3 (kC divFuelKey) f x y

def natDivDefn : Declaration .anon :=
  .defnDecl ⟨natDivName, [], natBinTy⟩
    (bLmT 0 kNat fun x d => bLmT d kNat fun y d => kDivFuel (kSucc (x d)) (x d) (y d))
    .abbrev

def divBaseGtCert : KExpr :=
  bLmP 0 kNat fun x d => bLmP d kNat fun y d =>
    bLmP d (kEq1 kBool (kBle (y d) (x d)) kFalse) fun hyx d =>
      kEqSubst d lvl1 kBool kFalse (kBle (y d) (x d))
        (kEqSymm lvl1 kBool (kBle (y d) (x d)) kFalse (hyx d))
        (kRefl1 kNat kZero)
        (fun b d => kEq1 kNat
          (kBoolIf kNat kZero
            (kBoolIf kNat kZero (kSucc (kDivFuel (x d) (kSub (x d) (y d)) (y d))) (kBle kOne (y d)))
            (b d))
          kZero)

def divBaseZeroCert : KExpr :=
  bLmP 0 kNat fun x d => bLmP d kNat fun y d =>
    bLmP d (kEq1 kBool (kBle kOne (y d)) kFalse) fun h1y d =>
      kEqSubst d lvl1 kBool kFalse (kBle kOne (y d))
        (kEqSymm lvl1 kBool (kBle kOne (y d)) kFalse (h1y d))
        (kBoolRec lvl0
          (bLmT d kBool fun b d => kEq1 kNat (kBoolIf kNat kZero kZero (b d)) kZero)
          (kRefl1 kNat kZero) (kRefl1 kNat kZero) (kBle (y d) (x d)))
        (fun b d => kEq1 kNat
          (kBoolIf kNat kZero
            (kBoolIf kNat kZero (kSucc (kDivFuel (x d) (kSub (x d) (y d)) (y d))) (b d))
            (kBle (y d) (x d)))
          kZero)

/-- `∀ f1 f2 x y, ble 1 y = true → ble x f1 = true → ble x f2 = true → divFuel f1 x y = divFuel f2 x y`. -/
def divFuelAgreeProof (bleSubOfGe1 : BVar) (d : Nat) : KExpr :=
  bLmP d kNat fun f1 d =>
    kNatRec lvl0
      (bLmT d kNat fun f1 d => bPiP d kNat fun f2 d => bPiP d kNat fun x d => bPiP d kNat fun y d =>
        bPiP d (kEq1 kBool (kBle kOne (y d)) kTrue) fun _ d =>
          bPiP d (kEq1 kBool (kBle (x d) (f1 d)) kTrue) fun _ d =>
            bPiP d (kEq1 kBool (kBle (x d) (f2 d)) kTrue) fun _ d =>
              kEq1 kNat (kDivFuel (f1 d) (x d) (y d)) (kDivFuel (f2 d) (x d) (y d)))
      (bLmP d kNat fun f2 d => bLmP d kNat fun x d =>
        kNatRec lvl0
          (bLmT d kNat fun x d => bPiP d kNat fun y d =>
            bPiP d (kEq1 kBool (kBle kOne (y d)) kTrue) fun _ d =>
              bPiP d (kEq1 kBool (kBle (x d) kZero) kTrue) fun _ d =>
                bPiP d (kEq1 kBool (kBle (x d) (f2 d)) kTrue) fun _ d =>
                  kEq1 kNat (kDivFuel kZero (x d) (y d)) (kDivFuel (f2 d) (x d) (y d)))
          (bLmP d kNat fun y d =>
            bLmP d (kEq1 kBool (kBle kOne (y d)) kTrue) fun h1y d =>
              bLmP d (kEq1 kBool (kBle kZero kZero) kTrue) fun _ d =>
                bLmP d (kEq1 kBool (kBle kZero (f2 d)) kTrue) fun _ d =>
                  kNatRec lvl0
                    (bLmT d kNat fun f2 d => kEq1 kNat kZero (kDivFuel (f2 d) kZero (y d)))
                    (kRefl1 kNat kZero)
                    (bLmP d kNat fun f2' d =>
                      bLmP d (kEq1 kNat kZero (kDivFuel (f2' d) kZero (y d))) fun _ d =>
                        kEqSubst d lvl1 kBool kFalse (kBle (y d) kZero)
                          (kEqSymm lvl1 kBool (kBle (y d) kZero) kFalse
                            (ap2 (bleZeroFalseProof d) (y d) (h1y d)))
                          (kRefl1 kNat kZero)
                          (fun b d => kEq1 kNat kZero
                            (kBoolIf kNat kZero
                              (kBoolIf kNat kZero
                                (kSucc (kDivFuel (f2' d) (kSub kZero (y d)) (y d)))
                                (kBle kOne (y d)))
                              (b d))))
                    (f2 d))
          (bLmP d kNat fun x' d =>
            bLmP d (bPiP d kNat fun y d =>
              bPiP d (kEq1 kBool (kBle kOne (y d)) kTrue) fun _ d =>
                bPiP d (kEq1 kBool (kBle (x' d) kZero) kTrue) fun _ d =>
                  bPiP d (kEq1 kBool (kBle (x' d) (f2 d)) kTrue) fun _ d =>
                    kEq1 kNat (kDivFuel kZero (x' d) (y d)) (kDivFuel (f2 d) (x' d) (y d))) fun _ d =>
              bLmP d kNat fun y d =>
                bLmP d (kEq1 kBool (kBle kOne (y d)) kTrue) fun _ d =>
                  bLmP d (kEq1 kBool (kBle (kSucc (x' d)) kZero) kTrue) fun hxf1 d =>
                    bLmP d (kEq1 kBool (kBle (kSucc (x' d)) (f2 d)) kTrue) fun _ d =>
                      kBoolFT (kEq1 kNat (kDivFuel kZero (kSucc (x' d)) (y d))
                        (kDivFuel (f2 d) (kSucc (x' d)) (y d))) (hxf1 d))
          (x d))
      (bLmP d kNat fun f1' d =>
        bLmP d (bPiP d kNat fun f2 d => bPiP d kNat fun x d => bPiP d kNat fun y d =>
          bPiP d (kEq1 kBool (kBle kOne (y d)) kTrue) fun _ d =>
            bPiP d (kEq1 kBool (kBle (x d) (f1' d)) kTrue) fun _ d =>
              bPiP d (kEq1 kBool (kBle (x d) (f2 d)) kTrue) fun _ d =>
                kEq1 kNat (kDivFuel (f1' d) (x d) (y d)) (kDivFuel (f2 d) (x d) (y d))) fun ih d =>
        bLmP d kNat fun f2 d =>
          kNatRec lvl0
            (bLmT d kNat fun f2 d => bPiP d kNat fun x d => bPiP d kNat fun y d =>
              bPiP d (kEq1 kBool (kBle kOne (y d)) kTrue) fun _ d =>
                bPiP d (kEq1 kBool (kBle (x d) (kSucc (f1' d))) kTrue) fun _ d =>
                  bPiP d (kEq1 kBool (kBle (x d) (f2 d)) kTrue) fun _ d =>
                    kEq1 kNat (kDivFuel (kSucc (f1' d)) (x d) (y d)) (kDivFuel (f2 d) (x d) (y d)))
            (bLmP d kNat fun x d =>
              kNatRec lvl0
                (bLmT d kNat fun x d => bPiP d kNat fun y d =>
                  bPiP d (kEq1 kBool (kBle kOne (y d)) kTrue) fun _ d =>
                    bPiP d (kEq1 kBool (kBle (x d) (kSucc (f1' d))) kTrue) fun _ d =>
                      bPiP d (kEq1 kBool (kBle (x d) kZero) kTrue) fun _ d =>
                        kEq1 kNat (kDivFuel (kSucc (f1' d)) (x d) (y d)) (kDivFuel kZero (x d) (y d)))
                (bLmP d kNat fun y d =>
                  bLmP d (kEq1 kBool (kBle kOne (y d)) kTrue) fun h1y d =>
                    bLmP d (kEq1 kBool (kBle kZero (kSucc (f1' d))) kTrue) fun _ d =>
                      bLmP d (kEq1 kBool (kBle kZero kZero) kTrue) fun _ d =>
                        kEqSubst d lvl1 kBool kFalse (kBle (y d) kZero)
                          (kEqSymm lvl1 kBool (kBle (y d) kZero) kFalse
                            (ap2 (bleZeroFalseProof d) (y d) (h1y d)))
                          (kRefl1 kNat kZero)
                          (fun b d => kEq1 kNat
                            (kBoolIf kNat kZero
                              (kBoolIf kNat kZero
                                (kSucc (kDivFuel (f1' d) (kSub kZero (y d)) (y d)))
                                (kBle kOne (y d)))
                              (b d))
                            kZero))
                (bLmP d kNat fun x' d =>
                  bLmP d (bPiP d kNat fun y d =>
                    bPiP d (kEq1 kBool (kBle kOne (y d)) kTrue) fun _ d =>
                      bPiP d (kEq1 kBool (kBle (x' d) (kSucc (f1' d))) kTrue) fun _ d =>
                        bPiP d (kEq1 kBool (kBle (x' d) kZero) kTrue) fun _ d =>
                          kEq1 kNat (kDivFuel (kSucc (f1' d)) (x' d) (y d)) (kDivFuel kZero (x' d) (y d))) fun _ d =>
                    bLmP d kNat fun y d =>
                      bLmP d (kEq1 kBool (kBle kOne (y d)) kTrue) fun _ d =>
                        bLmP d (kEq1 kBool (kBle (kSucc (x' d)) (kSucc (f1' d))) kTrue) fun _ d =>
                          bLmP d (kEq1 kBool (kBle (kSucc (x' d)) kZero) kTrue) fun hxf2 d =>
                            kBoolFT (kEq1 kNat (kDivFuel (kSucc (f1' d)) (kSucc (x' d)) (y d))
                              (kDivFuel kZero (kSucc (x' d)) (y d))) (hxf2 d))
                (x d))
            (bLmP d kNat fun f2' d =>
              bLmP d (bPiP d kNat fun x d => bPiP d kNat fun y d =>
                bPiP d (kEq1 kBool (kBle kOne (y d)) kTrue) fun _ d =>
                  bPiP d (kEq1 kBool (kBle (x d) (kSucc (f1' d))) kTrue) fun _ d =>
                    bPiP d (kEq1 kBool (kBle (x d) (f2' d)) kTrue) fun _ d =>
                      kEq1 kNat (kDivFuel (kSucc (f1' d)) (x d) (y d)) (kDivFuel (f2' d) (x d) (y d))) fun _ d =>
                bLmP d kNat fun x d => bLmP d kNat fun y d =>
                  bLmP d (kEq1 kBool (kBle kOne (y d)) kTrue) fun h1y d =>
                    bLmP d (kEq1 kBool (kBle (x d) (kSucc (f1' d))) kTrue) fun hxf1 d =>
                      bLmP d (kEq1 kBool (kBle (x d) (kSucc (f2' d))) kTrue) fun hxf2 d =>
                        kEqCongrArg lvl1 lvl1 kNat kNat
                          (bLmT d kNat fun r d =>
                            kBoolIf kNat kZero
                              (kBoolIf kNat kZero (kSucc (r d)) (kBle kOne (y d)))
                              (kBle (y d) (x d)))
                          (kDivFuel (f1' d) (kSub (x d) (y d)) (y d))
                          (kDivFuel (f2' d) (kSub (x d) (y d)) (y d))
                          (apN (ih d)
                            [f2' d, kSub (x d) (y d), y d, h1y d,
                             apN (bleSubOfGe1 d) [x d, y d, f1' d, h1y d, hxf1 d],
                             apN (bleSubOfGe1 d) [x d, y d, f2' d, h1y d, hxf2 d]]))
            (f2 d))
      (f1 d)

def divRecCert : KExpr :=
  ap (bLmP 0 bleReflTy fun bleRefl d =>
    ap (bLmP d bleTransTy fun bleTrans d =>
      ap (bLmP d bleSuccSelfTy fun bleSuccSelf d =>
        ap (bLmP d bleSubSelfTy fun bleSubSelf d =>
          ap (bLmP d bleSubOfGe1Ty fun bleSubOfGe1 d =>
            bLmP d kNat fun x d => bLmP d kNat fun y d =>
              bLmP d (kEq1 kBool (kBle (y d) (x d)) kTrue) fun hyx d =>
                bLmP d (kEq1 kBool (kBle kOne (y d)) kTrue) fun h1y d =>
                  kEqSubst d lvl1 kBool kTrue (kBle (y d) (x d))
                    (kEqSymm lvl1 kBool (kBle (y d) (x d)) kTrue (hyx d))
                    (kEqSubst d lvl1 kBool kTrue (kBle kOne (y d))
                      (kEqSymm lvl1 kBool (kBle kOne (y d)) kTrue (h1y d))
                      (kEqCongrArg lvl1 lvl1 kNat kNat (kC natSuccName)
                        (kDivFuel (x d) (kSub (x d) (y d)) (y d))
                        (kDivFuel (kSucc (kSub (x d) (y d))) (kSub (x d) (y d)) (y d))
                        (apN (divFuelAgreeProof bleSubOfGe1 d)
                          [x d, kSucc (kSub (x d) (y d)), kSub (x d) (y d), y d,
                           h1y d, ap2 (bleSubSelf d) (x d) (y d),
                           ap (bleSuccSelf d) (kSub (x d) (y d))]))
                      (fun b d => kEq1 kNat
                        (kBoolIf kNat kZero (kSucc (kDivFuel (x d) (kSub (x d) (y d)) (y d))) (b d))
                        (kSucc (kDivFuel (kSucc (kSub (x d) (y d))) (kSub (x d) (y d)) (y d)))))
                    (fun b d => kEq1 kNat
                      (kBoolIf kNat kZero
                        (kBoolIf kNat kZero (kSucc (kDivFuel (x d) (kSub (x d) (y d)) (y d))) (kBle kOne (y d)))
                        (b d))
                      (kSucc (kDivFuel (kSucc (kSub (x d) (y d))) (kSub (x d) (y d)) (y d)))))
          (bleSubOfGe1Proof bleTrans bleSubSelf d))
        (bleSubSelfProof bleRefl bleTrans bleSuccSelf d))
      bleSuccSelfProof)
    bleTransProof)
  bleReflProof

def modFuelDefn : Declaration .anon :=
  .defnDecl ⟨modFuelKey, [], natTernTy⟩
    (bLmT 0 kNat fun f d =>
      kNatRec lvl1 (bLmT d kNat fun _ _ => natBinTy)
        (bLmT d kNat fun x d => bLmT d kNat fun _ d => x d)
        (bLmT d kNat fun _ d => bLmT d natBinTy fun ih d =>
          bLmT d kNat fun x d => bLmT d kNat fun y d =>
            kBoolIf kNat (x d)
              (kBoolIf kNat (x d) (ap2 (ih d) (kSub (x d) (y d)) (y d)) (kBle kOne (y d)))
              (kBle (y d) (x d)))
        (f d)) .abbrev

def kModFuel (f x y : KExpr) : KExpr := ap3 (kC modFuelKey) f x y

def natModDefn : Declaration .anon :=
  .defnDecl ⟨natModName, [], natBinTy⟩
    (bLmT 0 kNat fun x d => bLmT d kNat fun y d => kModFuel (kSucc (x d)) (x d) (y d))
    .abbrev

def modBaseGtCert : KExpr :=
  bLmP 0 kNat fun x d => bLmP d kNat fun y d =>
    bLmP d (kEq1 kBool (kBle (y d) (x d)) kFalse) fun hyx d =>
      kEqSubst d lvl1 kBool kFalse (kBle (y d) (x d))
        (kEqSymm lvl1 kBool (kBle (y d) (x d)) kFalse (hyx d))
        (kRefl1 kNat (x d))
        (fun b d => kEq1 kNat
          (kBoolIf kNat (x d)
            (kBoolIf kNat (x d) (kModFuel (x d) (kSub (x d) (y d)) (y d)) (kBle kOne (y d)))
            (b d))
          (x d))

def modBaseZeroCert : KExpr :=
  bLmP 0 kNat fun x d => bLmP d kNat fun y d =>
    bLmP d (kEq1 kBool (kBle kOne (y d)) kFalse) fun h1y d =>
      kEqSubst d lvl1 kBool kFalse (kBle kOne (y d))
        (kEqSymm lvl1 kBool (kBle kOne (y d)) kFalse (h1y d))
        (kBoolRec lvl0
          (bLmT d kBool fun b d => kEq1 kNat (kBoolIf kNat (x d) (x d) (b d)) (x d))
          (kRefl1 kNat (x d)) (kRefl1 kNat (x d)) (kBle (y d) (x d)))
        (fun b d => kEq1 kNat
          (kBoolIf kNat (x d)
            (kBoolIf kNat (x d) (kModFuel (x d) (kSub (x d) (y d)) (y d)) (b d))
            (kBle (y d) (x d)))
          (x d))

/-- `∀ f1 f2 x y, ble 1 y = true → ble x f1 = true → ble x f2 = true → modFuel f1 x y = modFuel f2 x y`. -/
def modFuelAgreeProof (bleSubOfGe1 : BVar) (d : Nat) : KExpr :=
  bLmP d kNat fun f1 d =>
    kNatRec lvl0
      (bLmT d kNat fun f1 d => bPiP d kNat fun f2 d => bPiP d kNat fun x d => bPiP d kNat fun y d =>
        bPiP d (kEq1 kBool (kBle kOne (y d)) kTrue) fun _ d =>
          bPiP d (kEq1 kBool (kBle (x d) (f1 d)) kTrue) fun _ d =>
            bPiP d (kEq1 kBool (kBle (x d) (f2 d)) kTrue) fun _ d =>
              kEq1 kNat (kModFuel (f1 d) (x d) (y d)) (kModFuel (f2 d) (x d) (y d)))
      (bLmP d kNat fun f2 d => bLmP d kNat fun x d =>
        kNatRec lvl0
          (bLmT d kNat fun x d => bPiP d kNat fun y d =>
            bPiP d (kEq1 kBool (kBle kOne (y d)) kTrue) fun _ d =>
              bPiP d (kEq1 kBool (kBle (x d) kZero) kTrue) fun _ d =>
                bPiP d (kEq1 kBool (kBle (x d) (f2 d)) kTrue) fun _ d =>
                  kEq1 kNat (kModFuel kZero (x d) (y d)) (kModFuel (f2 d) (x d) (y d)))
          (bLmP d kNat fun y d =>
            bLmP d (kEq1 kBool (kBle kOne (y d)) kTrue) fun h1y d =>
              bLmP d (kEq1 kBool (kBle kZero kZero) kTrue) fun _ d =>
                bLmP d (kEq1 kBool (kBle kZero (f2 d)) kTrue) fun _ d =>
                  kNatRec lvl0
                    (bLmT d kNat fun f2 d => kEq1 kNat kZero (kModFuel (f2 d) kZero (y d)))
                    (kRefl1 kNat kZero)
                    (bLmP d kNat fun f2' d =>
                      bLmP d (kEq1 kNat kZero (kModFuel (f2' d) kZero (y d))) fun _ d =>
                        kEqSubst d lvl1 kBool kFalse (kBle (y d) kZero)
                          (kEqSymm lvl1 kBool (kBle (y d) kZero) kFalse
                            (ap2 (bleZeroFalseProof d) (y d) (h1y d)))
                          (kRefl1 kNat kZero)
                          (fun b d => kEq1 kNat kZero
                            (kBoolIf kNat kZero
                              (kBoolIf kNat kZero
                                (kModFuel (f2' d) (kSub kZero (y d)) (y d))
                                (kBle kOne (y d)))
                              (b d))))
                    (f2 d))
          (bLmP d kNat fun x' d =>
            bLmP d (bPiP d kNat fun y d =>
              bPiP d (kEq1 kBool (kBle kOne (y d)) kTrue) fun _ d =>
                bPiP d (kEq1 kBool (kBle (x' d) kZero) kTrue) fun _ d =>
                  bPiP d (kEq1 kBool (kBle (x' d) (f2 d)) kTrue) fun _ d =>
                    kEq1 kNat (kModFuel kZero (x' d) (y d)) (kModFuel (f2 d) (x' d) (y d))) fun _ d =>
              bLmP d kNat fun y d =>
                bLmP d (kEq1 kBool (kBle kOne (y d)) kTrue) fun _ d =>
                  bLmP d (kEq1 kBool (kBle (kSucc (x' d)) kZero) kTrue) fun hxf1 d =>
                    bLmP d (kEq1 kBool (kBle (kSucc (x' d)) (f2 d)) kTrue) fun _ d =>
                      kBoolFT (kEq1 kNat (kModFuel kZero (kSucc (x' d)) (y d))
                        (kModFuel (f2 d) (kSucc (x' d)) (y d))) (hxf1 d))
          (x d))
      (bLmP d kNat fun f1' d =>
        bLmP d (bPiP d kNat fun f2 d => bPiP d kNat fun x d => bPiP d kNat fun y d =>
          bPiP d (kEq1 kBool (kBle kOne (y d)) kTrue) fun _ d =>
            bPiP d (kEq1 kBool (kBle (x d) (f1' d)) kTrue) fun _ d =>
              bPiP d (kEq1 kBool (kBle (x d) (f2 d)) kTrue) fun _ d =>
                kEq1 kNat (kModFuel (f1' d) (x d) (y d)) (kModFuel (f2 d) (x d) (y d))) fun ih d =>
        bLmP d kNat fun f2 d =>
          kNatRec lvl0
            (bLmT d kNat fun f2 d => bPiP d kNat fun x d => bPiP d kNat fun y d =>
              bPiP d (kEq1 kBool (kBle kOne (y d)) kTrue) fun _ d =>
                bPiP d (kEq1 kBool (kBle (x d) (kSucc (f1' d))) kTrue) fun _ d =>
                  bPiP d (kEq1 kBool (kBle (x d) (f2 d)) kTrue) fun _ d =>
                    kEq1 kNat (kModFuel (kSucc (f1' d)) (x d) (y d)) (kModFuel (f2 d) (x d) (y d)))
            (bLmP d kNat fun x d =>
              kNatRec lvl0
                (bLmT d kNat fun x d => bPiP d kNat fun y d =>
                  bPiP d (kEq1 kBool (kBle kOne (y d)) kTrue) fun _ d =>
                    bPiP d (kEq1 kBool (kBle (x d) (kSucc (f1' d))) kTrue) fun _ d =>
                      bPiP d (kEq1 kBool (kBle (x d) kZero) kTrue) fun _ d =>
                        kEq1 kNat (kModFuel (kSucc (f1' d)) (x d) (y d)) (kModFuel kZero (x d) (y d)))
                (bLmP d kNat fun y d =>
                  bLmP d (kEq1 kBool (kBle kOne (y d)) kTrue) fun h1y d =>
                    bLmP d (kEq1 kBool (kBle kZero (kSucc (f1' d))) kTrue) fun _ d =>
                      bLmP d (kEq1 kBool (kBle kZero kZero) kTrue) fun _ d =>
                        kEqSubst d lvl1 kBool kFalse (kBle (y d) kZero)
                          (kEqSymm lvl1 kBool (kBle (y d) kZero) kFalse
                            (ap2 (bleZeroFalseProof d) (y d) (h1y d)))
                          (kRefl1 kNat kZero)
                          (fun b d => kEq1 kNat
                            (kBoolIf kNat kZero
                              (kBoolIf kNat kZero
                                (kModFuel (f1' d) (kSub kZero (y d)) (y d))
                                (kBle kOne (y d)))
                              (b d))
                            kZero))
                (bLmP d kNat fun x' d =>
                  bLmP d (bPiP d kNat fun y d =>
                    bPiP d (kEq1 kBool (kBle kOne (y d)) kTrue) fun _ d =>
                      bPiP d (kEq1 kBool (kBle (x' d) (kSucc (f1' d))) kTrue) fun _ d =>
                        bPiP d (kEq1 kBool (kBle (x' d) kZero) kTrue) fun _ d =>
                          kEq1 kNat (kModFuel (kSucc (f1' d)) (x' d) (y d)) (kModFuel kZero (x' d) (y d))) fun _ d =>
                    bLmP d kNat fun y d =>
                      bLmP d (kEq1 kBool (kBle kOne (y d)) kTrue) fun _ d =>
                        bLmP d (kEq1 kBool (kBle (kSucc (x' d)) (kSucc (f1' d))) kTrue) fun _ d =>
                          bLmP d (kEq1 kBool (kBle (kSucc (x' d)) kZero) kTrue) fun hxf2 d =>
                            kBoolFT (kEq1 kNat (kModFuel (kSucc (f1' d)) (kSucc (x' d)) (y d))
                              (kModFuel kZero (kSucc (x' d)) (y d))) (hxf2 d))
                (x d))
            (bLmP d kNat fun f2' d =>
              bLmP d (bPiP d kNat fun x d => bPiP d kNat fun y d =>
                bPiP d (kEq1 kBool (kBle kOne (y d)) kTrue) fun _ d =>
                  bPiP d (kEq1 kBool (kBle (x d) (kSucc (f1' d))) kTrue) fun _ d =>
                    bPiP d (kEq1 kBool (kBle (x d) (f2' d)) kTrue) fun _ d =>
                      kEq1 kNat (kModFuel (kSucc (f1' d)) (x d) (y d)) (kModFuel (f2' d) (x d) (y d))) fun _ d =>
                bLmP d kNat fun x d => bLmP d kNat fun y d =>
                  bLmP d (kEq1 kBool (kBle kOne (y d)) kTrue) fun h1y d =>
                    bLmP d (kEq1 kBool (kBle (x d) (kSucc (f1' d))) kTrue) fun hxf1 d =>
                      bLmP d (kEq1 kBool (kBle (x d) (kSucc (f2' d))) kTrue) fun hxf2 d =>
                        kEqCongrArg lvl1 lvl1 kNat kNat
                          (bLmT d kNat fun r d =>
                            kBoolIf kNat (x d)
                              (kBoolIf kNat (x d) (r d) (kBle kOne (y d)))
                              (kBle (y d) (x d)))
                          (kModFuel (f1' d) (kSub (x d) (y d)) (y d))
                          (kModFuel (f2' d) (kSub (x d) (y d)) (y d))
                          (apN (ih d)
                            [f2' d, kSub (x d) (y d), y d, h1y d,
                             apN (bleSubOfGe1 d) [x d, y d, f1' d, h1y d, hxf1 d],
                             apN (bleSubOfGe1 d) [x d, y d, f2' d, h1y d, hxf2 d]]))
            (f2 d))
      (f1 d)

def modRecCert : KExpr :=
  ap (bLmP 0 bleReflTy fun bleRefl d =>
    ap (bLmP d bleTransTy fun bleTrans d =>
      ap (bLmP d bleSuccSelfTy fun bleSuccSelf d =>
        ap (bLmP d bleSubSelfTy fun bleSubSelf d =>
          ap (bLmP d bleSubOfGe1Ty fun bleSubOfGe1 d =>
            bLmP d kNat fun x d => bLmP d kNat fun y d =>
              bLmP d (kEq1 kBool (kBle (y d) (x d)) kTrue) fun hyx d =>
                bLmP d (kEq1 kBool (kBle kOne (y d)) kTrue) fun h1y d =>
                  kEqSubst d lvl1 kBool kTrue (kBle (y d) (x d))
                    (kEqSymm lvl1 kBool (kBle (y d) (x d)) kTrue (hyx d))
                    (kEqSubst d lvl1 kBool kTrue (kBle kOne (y d))
                      (kEqSymm lvl1 kBool (kBle kOne (y d)) kTrue (h1y d))
                      (apN (modFuelAgreeProof bleSubOfGe1 d)
                        [x d, kSucc (kSub (x d) (y d)), kSub (x d) (y d), y d,
                         h1y d, ap2 (bleSubSelf d) (x d) (y d),
                         ap (bleSuccSelf d) (kSub (x d) (y d))])
                      (fun b d => kEq1 kNat
                        (kBoolIf kNat (x d) (kModFuel (x d) (kSub (x d) (y d)) (y d)) (b d))
                        (kModFuel (kSucc (kSub (x d) (y d))) (kSub (x d) (y d)) (y d))))
                    (fun b d => kEq1 kNat
                      (kBoolIf kNat (x d)
                        (kBoolIf kNat (x d) (kModFuel (x d) (kSub (x d) (y d)) (y d)) (kBle kOne (y d)))
                        (b d))
                      (kModFuel (kSucc (kSub (x d) (y d))) (kSub (x d) (y d)) (y d))))
          (bleSubOfGe1Proof bleTrans bleSubSelf d))
        (bleSubSelfProof bleRefl bleTrans bleSuccSelf d))
      bleSuccSelfProof)
    bleTransProof)
  bleReflProof

def bitVecOfNatDefn : Declaration .anon :=
  .defnDecl ⟨.role .bitVecOfNat, [], exactRoleTy .bitVecOfNat⟩
    (bLmT 0 kNat fun n d => bLmT d kNat fun i d => kMod (i d) (kPow kTwo (n d))) .abbrev

def chunk3a : List (Declaration .anon) := [divFuelDefn, natDivDefn]
def chunk3b : List (Declaration .anon) := [modFuelDefn, natModDefn, bitVecOfNatDefn]

/-! ## Chunk 4: `Nat.gcd`, `Nat.shiftLeft`, `Nat.shiftRight` -/

def gcdFuelDefn : Declaration .anon :=
  .defnDecl ⟨gcdFuelKey, [], natTernTy⟩
    (bLmT 0 kNat fun f d =>
      kNatRec lvl1 (bLmT d kNat fun _ _ => natBinTy)
        (bLmT d kNat fun _ d => bLmT d kNat fun y d => y d)
        (bLmT d kNat fun _ d => bLmT d natBinTy fun ih d =>
          bLmT d kNat fun x d => bLmT d kNat fun y d =>
            kNatRec lvl1 (bLmT d kNat fun _ _ => kNat) (y d)
              (bLmT d kNat fun _ d => bLmT d kNat fun _ d =>
                ap2 (ih d) (kMod (y d) (x d)) (x d))
              (x d))
        (f d)) .abbrev

def kGcdFuel (f x y : KExpr) : KExpr := ap3 (kC gcdFuelKey) f x y

def natGcdDefn : Declaration .anon :=
  .defnDecl ⟨natGcdName, [], natBinTy⟩
    (bLmT 0 kNat fun x d => bLmT d kNat fun y d => kGcdFuel (x d) (x d) (y d)) .abbrev

def gcdBaseCert : KExpr :=
  bLmP 0 kNat fun x d => bLmP d kNat fun y d =>
    kNatRec lvl0
      (bLmT d kNat fun x d =>
        bPiP d (kEq1 kBool (kBle kOne (x d)) kFalse) fun _ d =>
          kEq1 kNat (kGcdFuel (x d) (x d) (y d)) (y d))
      (bLmP d (kEq1 kBool (kBle kOne kZero) kFalse) fun _ d => kRefl1 kNat (y d))
      (bLmP d kNat fun x' d =>
        bLmP d (bPiP d (kEq1 kBool (kBle kOne (x' d)) kFalse) fun _ d =>
          kEq1 kNat (kGcdFuel (x' d) (x' d) (y d)) (y d)) fun _ d =>
          bLmP d (kEq1 kBool (kBle kOne (kSucc (x' d))) kFalse) fun h d =>
            kBoolTF (kEq1 kNat (kGcdFuel (kSucc (x' d)) (kSucc (x' d)) (y d)) (y d)) (h d))
      (x d)

/-- `∀ y k, ble (mod y (succ k)) k = true` (via `modFuel` induction). -/
def modLtSuccTy : KExpr :=
  bPiP 0 kNat fun y d => bPiP d kNat fun k d =>
    kEq1 kBool (kBle (kMod (y d) (kSucc (k d))) (k d)) kTrue

def modLtSuccProof (bleSubOfGe1 : BVar) (d : Nat) : KExpr :=
  let aux : KExpr :=
    bLmP d kNat fun f d =>
      kNatRec lvl0
        (bLmT d kNat fun f d => bPiP d kNat fun y d => bPiP d kNat fun k d =>
          bPiP d (kEq1 kBool (kBle (y d) (f d)) kTrue) fun _ d =>
            kEq1 kBool (kBle (kModFuel (f d) (y d) (kSucc (k d))) (k d)) kTrue)
        (bLmP d kNat fun y d =>
          kNatRec lvl0
            (bLmT d kNat fun y d => bPiP d kNat fun k d =>
              bPiP d (kEq1 kBool (kBle (y d) kZero) kTrue) fun _ d =>
                kEq1 kBool (kBle (kModFuel kZero (y d) (kSucc (k d))) (k d)) kTrue)
            (bLmP d kNat fun k d =>
              bLmP d (kEq1 kBool (kBle kZero kZero) kTrue) fun _ _ => kRefl1 kBool kTrue)
            (bLmP d kNat fun y' d =>
              bLmP d (bPiP d kNat fun k d =>
                bPiP d (kEq1 kBool (kBle (y' d) kZero) kTrue) fun _ d =>
                  kEq1 kBool (kBle (kModFuel kZero (y' d) (kSucc (k d))) (k d)) kTrue) fun _ d =>
                bLmP d kNat fun k d =>
                  bLmP d (kEq1 kBool (kBle (kSucc (y' d)) kZero) kTrue) fun hy d =>
                    kBoolFT (kEq1 kBool (kBle (kModFuel kZero (kSucc (y' d)) (kSucc (k d))) (k d)) kTrue)
                      (hy d))
            (y d))
        (bLmP d kNat fun f' d =>
          bLmP d (bPiP d kNat fun y d => bPiP d kNat fun k d =>
            bPiP d (kEq1 kBool (kBle (y d) (f' d)) kTrue) fun _ d =>
              kEq1 kBool (kBle (kModFuel (f' d) (y d) (kSucc (k d))) (k d)) kTrue) fun ih d =>
            bLmP d kNat fun y d => bLmP d kNat fun k d =>
              bLmP d (kEq1 kBool (kBle (y d) (kSucc (f' d))) kTrue) fun hyf d =>
                ap
                  (kBoolRec lvl0
                    (bLmT d kBool fun b d =>
                      bPiP d (kEq1 kBool (kBle (kSucc (k d)) (y d)) (b d)) fun _ d =>
                        kEq1 kBool (kBle (kBoolIf kNat (y d)
                          (kModFuel (f' d) (kSub (y d) (kSucc (k d))) (kSucc (k d))) (b d)) (k d)) kTrue)
                    (bLmP d (kEq1 kBool (kBle (kSucc (k d)) (y d)) kFalse) fun hbf d =>
                      apN (bleOfSuccFalseProof d) [k d, y d, hbf d])
                    (bLmP d (kEq1 kBool (kBle (kSucc (k d)) (y d)) kTrue) fun _ d =>
                      apN (ih d) [kSub (y d) (kSucc (k d)), k d,
                        apN (bleSubOfGe1 d)
                          [y d, kSucc (k d), f' d, kRefl1 kBool kTrue, hyf d]])
                    (kBle (kSucc (k d)) (y d)))
                  (kRefl1 kBool (kBle (kSucc (k d)) (y d))))
        (f d)
  bLmP d kNat fun y d => bLmP d kNat fun k d =>
    apN (aux.liftLooseBVars 2 0)
      [kSucc (y d), y d, k d, ap bleSuccSelfProof (y d)]

/-- `∀ f1 f2 x y, ble x f1 = true → ble x f2 = true → gcdFuel f1 x y = gcdFuel f2 x y`. -/
def gcdFuelAgreeProof (bleTrans modLtSucc : BVar) (d : Nat) : KExpr :=
  bLmP d kNat fun f1 d =>
    kNatRec lvl0
      (bLmT d kNat fun f1 d => bPiP d kNat fun f2 d => bPiP d kNat fun x d => bPiP d kNat fun y d =>
        bPiP d (kEq1 kBool (kBle (x d) (f1 d)) kTrue) fun _ d =>
          bPiP d (kEq1 kBool (kBle (x d) (f2 d)) kTrue) fun _ d =>
            kEq1 kNat (kGcdFuel (f1 d) (x d) (y d)) (kGcdFuel (f2 d) (x d) (y d)))
      (bLmP d kNat fun f2 d => bLmP d kNat fun x d =>
        kNatRec lvl0
          (bLmT d kNat fun x d => bPiP d kNat fun y d =>
            bPiP d (kEq1 kBool (kBle (x d) kZero) kTrue) fun _ d =>
              bPiP d (kEq1 kBool (kBle (x d) (f2 d)) kTrue) fun _ d =>
                kEq1 kNat (kGcdFuel kZero (x d) (y d)) (kGcdFuel (f2 d) (x d) (y d)))
          (bLmP d kNat fun y d =>
            bLmP d (kEq1 kBool (kBle kZero kZero) kTrue) fun _ d =>
              bLmP d (kEq1 kBool (kBle kZero (f2 d)) kTrue) fun _ d =>
                kNatRec lvl0
                  (bLmT d kNat fun f2 d => kEq1 kNat (y d) (kGcdFuel (f2 d) kZero (y d)))
                  (kRefl1 kNat (y d))
                  (bLmP d kNat fun f2' d => bLmP d (kEq1 kNat (y d) (kGcdFuel (f2' d) kZero (y d))) fun _ d =>
                    kRefl1 kNat (y d))
                  (f2 d))
          (bLmP d kNat fun x' d =>
            bLmP d (bPiP d kNat fun y d =>
              bPiP d (kEq1 kBool (kBle (x' d) kZero) kTrue) fun _ d =>
                bPiP d (kEq1 kBool (kBle (x' d) (f2 d)) kTrue) fun _ d =>
                  kEq1 kNat (kGcdFuel kZero (x' d) (y d)) (kGcdFuel (f2 d) (x' d) (y d))) fun _ d =>
              bLmP d kNat fun y d =>
                bLmP d (kEq1 kBool (kBle (kSucc (x' d)) kZero) kTrue) fun hxf1 d =>
                  bLmP d (kEq1 kBool (kBle (kSucc (x' d)) (f2 d)) kTrue) fun _ d =>
                    kBoolFT (kEq1 kNat (kGcdFuel kZero (kSucc (x' d)) (y d))
                      (kGcdFuel (f2 d) (kSucc (x' d)) (y d))) (hxf1 d))
          (x d))
      (bLmP d kNat fun f1' d =>
        bLmP d (bPiP d kNat fun f2 d => bPiP d kNat fun x d => bPiP d kNat fun y d =>
          bPiP d (kEq1 kBool (kBle (x d) (f1' d)) kTrue) fun _ d =>
            bPiP d (kEq1 kBool (kBle (x d) (f2 d)) kTrue) fun _ d =>
              kEq1 kNat (kGcdFuel (f1' d) (x d) (y d)) (kGcdFuel (f2 d) (x d) (y d))) fun ih d =>
        bLmP d kNat fun f2 d =>
          kNatRec lvl0
            (bLmT d kNat fun f2 d => bPiP d kNat fun x d => bPiP d kNat fun y d =>
              bPiP d (kEq1 kBool (kBle (x d) (kSucc (f1' d))) kTrue) fun _ d =>
                bPiP d (kEq1 kBool (kBle (x d) (f2 d)) kTrue) fun _ d =>
                  kEq1 kNat (kGcdFuel (kSucc (f1' d)) (x d) (y d)) (kGcdFuel (f2 d) (x d) (y d)))
            (bLmP d kNat fun x d =>
              kNatRec lvl0
                (bLmT d kNat fun x d => bPiP d kNat fun y d =>
                  bPiP d (kEq1 kBool (kBle (x d) (kSucc (f1' d))) kTrue) fun _ d =>
                    bPiP d (kEq1 kBool (kBle (x d) kZero) kTrue) fun _ d =>
                      kEq1 kNat (kGcdFuel (kSucc (f1' d)) (x d) (y d)) (kGcdFuel kZero (x d) (y d)))
                (bLmP d kNat fun y d =>
                  bLmP d (kEq1 kBool (kBle kZero (kSucc (f1' d))) kTrue) fun _ d =>
                    bLmP d (kEq1 kBool (kBle kZero kZero) kTrue) fun _ d => kRefl1 kNat (y d))
                (bLmP d kNat fun x' d =>
                  bLmP d (bPiP d kNat fun y d =>
                    bPiP d (kEq1 kBool (kBle (x' d) (kSucc (f1' d))) kTrue) fun _ d =>
                      bPiP d (kEq1 kBool (kBle (x' d) kZero) kTrue) fun _ d =>
                        kEq1 kNat (kGcdFuel (kSucc (f1' d)) (x' d) (y d)) (kGcdFuel kZero (x' d) (y d))) fun _ d =>
                    bLmP d kNat fun y d =>
                      bLmP d (kEq1 kBool (kBle (kSucc (x' d)) (kSucc (f1' d))) kTrue) fun _ d =>
                        bLmP d (kEq1 kBool (kBle (kSucc (x' d)) kZero) kTrue) fun hxf2 d =>
                          kBoolFT (kEq1 kNat (kGcdFuel (kSucc (f1' d)) (kSucc (x' d)) (y d))
                            (kGcdFuel kZero (kSucc (x' d)) (y d))) (hxf2 d))
                (x d))
            (bLmP d kNat fun f2' d =>
              bLmP d (bPiP d kNat fun x d => bPiP d kNat fun y d =>
                bPiP d (kEq1 kBool (kBle (x d) (kSucc (f1' d))) kTrue) fun _ d =>
                  bPiP d (kEq1 kBool (kBle (x d) (f2' d)) kTrue) fun _ d =>
                    kEq1 kNat (kGcdFuel (kSucc (f1' d)) (x d) (y d)) (kGcdFuel (f2' d) (x d) (y d))) fun _ d =>
                bLmP d kNat fun x d =>
                  kNatRec lvl0
                    (bLmT d kNat fun x d => bPiP d kNat fun y d =>
                      bPiP d (kEq1 kBool (kBle (x d) (kSucc (f1' d))) kTrue) fun _ d =>
                        bPiP d (kEq1 kBool (kBle (x d) (kSucc (f2' d))) kTrue) fun _ d =>
                          kEq1 kNat (kGcdFuel (kSucc (f1' d)) (x d) (y d)) (kGcdFuel (kSucc (f2' d)) (x d) (y d)))
                    (bLmP d kNat fun y d =>
                      bLmP d (kEq1 kBool (kBle kZero (kSucc (f1' d))) kTrue) fun _ d =>
                        bLmP d (kEq1 kBool (kBle kZero (kSucc (f2' d))) kTrue) fun _ d => kRefl1 kNat (y d))
                    (bLmP d kNat fun x' d =>
                      bLmP d (bPiP d kNat fun y d =>
                        bPiP d (kEq1 kBool (kBle (x' d) (kSucc (f1' d))) kTrue) fun _ d =>
                          bPiP d (kEq1 kBool (kBle (x' d) (kSucc (f2' d))) kTrue) fun _ d =>
                            kEq1 kNat (kGcdFuel (kSucc (f1' d)) (x' d) (y d)) (kGcdFuel (kSucc (f2' d)) (x' d) (y d))) fun _ d =>
                        bLmP d kNat fun y d =>
                          bLmP d (kEq1 kBool (kBle (kSucc (x' d)) (kSucc (f1' d))) kTrue) fun hxf1 d =>
                            bLmP d (kEq1 kBool (kBle (kSucc (x' d)) (kSucc (f2' d))) kTrue) fun hxf2 d =>
                              apN (ih d)
                                [f2' d, kMod (y d) (kSucc (x' d)), kSucc (x' d),
                                 apN (bleTrans d)
                                   [kMod (y d) (kSucc (x' d)), x' d, f1' d,
                                    ap2 (modLtSucc d) (y d) (x' d), hxf1 d],
                                 apN (bleTrans d)
                                   [kMod (y d) (kSucc (x' d)), x' d, f2' d,
                                    ap2 (modLtSucc d) (y d) (x' d), hxf2 d]])
                    (x d))
            (f2 d))
      (f1 d)

def gcdRecCert : KExpr :=
  ap (bLmP 0 bleReflTy fun bleRefl d =>
    ap (bLmP d bleTransTy fun bleTrans d =>
      ap (bLmP d bleSuccSelfTy fun bleSuccSelf d =>
        ap (bLmP d bleSubSelfTy fun bleSubSelf d =>
          ap (bLmP d bleSubOfGe1Ty fun bleSubOfGe1 d =>
            ap (bLmP d modLtSuccTy fun modLtSucc d =>
              bLmP d kNat fun x d => bLmP d kNat fun y d =>
                kNatRec lvl0
                  (bLmT d kNat fun x d =>
                    bPiP d (kEq1 kBool (kBle kOne (x d)) kTrue) fun _ d =>
                      kEq1 kNat (kGcdFuel (x d) (x d) (y d))
                        (kGcdFuel (kMod (y d) (x d)) (kMod (y d) (x d)) (x d)))
                  (bLmP d (kEq1 kBool (kBle kOne kZero) kTrue) fun h d =>
                    kBoolFT (kEq1 kNat (kGcdFuel kZero kZero (y d))
                      (kGcdFuel (kMod (y d) kZero) (kMod (y d) kZero) kZero)) (h d))
                  (bLmP d kNat fun k d =>
                    bLmP d (bPiP d (kEq1 kBool (kBle kOne (k d)) kTrue) fun _ d =>
                      kEq1 kNat (kGcdFuel (k d) (k d) (y d))
                        (kGcdFuel (kMod (y d) (k d)) (kMod (y d) (k d)) (k d))) fun _ d =>
                      bLmP d (kEq1 kBool (kBle kOne (kSucc (k d))) kTrue) fun _ d =>
                        apN (gcdFuelAgreeProof bleTrans modLtSucc d)
                          [k d, kMod (y d) (kSucc (k d)), kMod (y d) (kSucc (k d)), kSucc (k d),
                           ap2 (modLtSucc d) (y d) (k d),
                           ap (bleRefl d) (kMod (y d) (kSucc (k d)))])
                  (x d))
            (modLtSuccProof bleSubOfGe1 d))
          (bleSubOfGe1Proof bleTrans bleSubSelf d))
        (bleSubSelfProof bleRefl bleTrans bleSuccSelf d))
      bleSuccSelfProof)
    bleTransProof)
  bleReflProof

def natShiftLeftDefn : Declaration .anon :=
  .defnDecl ⟨natShiftLeftName, [], natBinTy⟩
    (bLmT 0 kNat fun x d => bLmT d kNat fun y d =>
      ap (kNatRec lvl1 (bLmT d kNat fun _ _ => natUnTy)
        (bLmT d kNat fun a d => a d)
        (bLmT d kNat fun _ d => bLmT d natUnTy fun ih d =>
          bLmT d kNat fun a d => ap (ih d) (kMul kTwo (a d)))
        (y d)) (x d)) .abbrev

def shiftLeftRecCert : KExpr :=
  bLmP 0 kNat fun x d => bLmP d kNat fun y d =>
    kNatRec lvl0
      (bLmT d kNat fun y d =>
        bPiP d (kEq1 kBool (kBle kOne (y d)) kTrue) fun _ d =>
          kEq1 kNat (ap2 (kC natShiftLeftName) (x d) (y d))
            (ap2 (kC natShiftLeftName) (kMul kTwo (x d)) (kSub (y d) kOne)))
      (bLmP d (kEq1 kBool (kBle kOne kZero) kTrue) fun h d =>
        kBoolFT (kEq1 kNat (ap2 (kC natShiftLeftName) (x d) kZero)
          (ap2 (kC natShiftLeftName) (kMul kTwo (x d)) (kSub kZero kOne))) (h d))
      (bLmP d kNat fun k d =>
        bLmP d (bPiP d (kEq1 kBool (kBle kOne (k d)) kTrue) fun _ d =>
          kEq1 kNat (ap2 (kC natShiftLeftName) (x d) (k d))
            (ap2 (kC natShiftLeftName) (kMul kTwo (x d)) (kSub (k d) kOne))) fun _ d =>
          bLmP d (kEq1 kBool (kBle kOne (kSucc (k d))) kTrue) fun _ d =>
            kRefl1 kNat (ap2 (kC natShiftLeftName) (kMul kTwo (x d)) (k d)))
      (y d)

def shiftLeftBaseCert : KExpr :=
  bLmP 0 kNat fun x d => bLmP d kNat fun y d =>
    kNatRec lvl0
      (bLmT d kNat fun y d =>
        bPiP d (kEq1 kBool (kBle kOne (y d)) kFalse) fun _ d =>
          kEq1 kNat (ap2 (kC natShiftLeftName) (x d) (y d)) (x d))
      (bLmP d (kEq1 kBool (kBle kOne kZero) kFalse) fun _ d => kRefl1 kNat (x d))
      (bLmP d kNat fun k d =>
        bLmP d (bPiP d (kEq1 kBool (kBle kOne (k d)) kFalse) fun _ d =>
          kEq1 kNat (ap2 (kC natShiftLeftName) (x d) (k d)) (x d)) fun _ d =>
          bLmP d (kEq1 kBool (kBle kOne (kSucc (k d))) kFalse) fun h d =>
            kBoolTF (kEq1 kNat (ap2 (kC natShiftLeftName) (x d) (kSucc (k d))) (x d)) (h d))
      (y d)

def natShiftRightDefn : Declaration .anon :=
  .defnDecl ⟨natShiftRightName, [], natBinTy⟩
    (bLmT 0 kNat fun x d => bLmT d kNat fun y d =>
      kNatRec lvl1 (bLmT d kNat fun _ _ => kNat) (x d)
        (bLmT d kNat fun _ d => bLmT d kNat fun ih d => kDiv (ih d) kTwo) (y d)) .abbrev

def shiftRightRecCert : KExpr :=
  bLmP 0 kNat fun x d => bLmP d kNat fun y d =>
    kNatRec lvl0
      (bLmT d kNat fun y d =>
        bPiP d (kEq1 kBool (kBle kOne (y d)) kTrue) fun _ d =>
          kEq1 kNat (ap2 (kC natShiftRightName) (x d) (y d))
            (kDiv (ap2 (kC natShiftRightName) (x d) (kSub (y d) kOne)) kTwo))
      (bLmP d (kEq1 kBool (kBle kOne kZero) kTrue) fun h d =>
        kBoolFT (kEq1 kNat (ap2 (kC natShiftRightName) (x d) kZero)
          (kDiv (ap2 (kC natShiftRightName) (x d) (kSub kZero kOne)) kTwo)) (h d))
      (bLmP d kNat fun k d =>
        bLmP d (bPiP d (kEq1 kBool (kBle kOne (k d)) kTrue) fun _ d =>
          kEq1 kNat (ap2 (kC natShiftRightName) (x d) (k d))
            (kDiv (ap2 (kC natShiftRightName) (x d) (kSub (k d) kOne)) kTwo)) fun _ d =>
          bLmP d (kEq1 kBool (kBle kOne (kSucc (k d))) kTrue) fun _ d =>
            kRefl1 kNat (kDiv (ap2 (kC natShiftRightName) (x d) (k d)) kTwo))
      (y d)

def shiftRightBaseCert : KExpr :=
  bLmP 0 kNat fun x d => bLmP d kNat fun y d =>
    kNatRec lvl0
      (bLmT d kNat fun y d =>
        bPiP d (kEq1 kBool (kBle kOne (y d)) kFalse) fun _ d =>
          kEq1 kNat (ap2 (kC natShiftRightName) (x d) (y d)) (x d))
      (bLmP d (kEq1 kBool (kBle kOne kZero) kFalse) fun _ d => kRefl1 kNat (x d))
      (bLmP d kNat fun k d =>
        bLmP d (bPiP d (kEq1 kBool (kBle kOne (k d)) kFalse) fun _ d =>
          kEq1 kNat (ap2 (kC natShiftRightName) (x d) (k d)) (x d)) fun _ d =>
          bLmP d (kEq1 kBool (kBle kOne (kSucc (k d))) kFalse) fun h d =>
            kBoolTF (kEq1 kNat (ap2 (kC natShiftRightName) (x d) (kSucc (k d))) (x d)) (h d))
      (y d)

def chunk4a : List (Declaration .anon) := [gcdFuelDefn, natGcdDefn]
def chunk4b : List (Declaration .anon) := [natShiftLeftDefn, natShiftRightDefn]

/-! ## Chunk 5: `bitFuel`, `Nat.land`, `Nat.lor`, `Nat.xor` -/

def bitFuelTy : KExpr :=
  bPiT 0 natUnTy fun _ d => bPiT d natBinTy fun _ _ => natTernTy

def bitFuelDefn : Declaration .anon :=
  .defnDecl ⟨bitFuelKey, [], bitFuelTy⟩
    (bLmT 0 natUnTy fun base d => bLmT d natBinTy fun comb d => bLmT d kNat fun f d =>
      kNatRec lvl1 (bLmT d kNat fun _ _ => natBinTy)
        (bLmT d kNat fun _ d => bLmT d kNat fun y d => ap (base d) (y d))
        (bLmT d kNat fun _ d => bLmT d natBinTy fun ih d =>
          bLmT d kNat fun x d => bLmT d kNat fun y d =>
            kNatRec lvl1 (bLmT d kNat fun _ _ => kNat) (ap (base d) (y d))
              (bLmT d kNat fun _ d => bLmT d kNat fun _ d =>
                kAdd (kMul kTwo (ap2 (ih d) (kDiv (x d) kTwo) (kDiv (y d) kTwo)))
                  (ap2 (comb d) (kMod (x d) kTwo) (kMod (y d) kTwo)))
              (x d))
        (f d)) .abbrev

def kBitFuel (base comb f x y : KExpr) : KExpr :=
  apN (kC bitFuelKey) [base, comb, f, x, y]

def landBaseFn : KExpr := bLmT 0 kNat fun _ _ => kZero
def landCombFn : KExpr := bLmT 0 kNat fun a d => bLmT d kNat fun b d => kMul (a d) (b d)

def lorBaseFn : KExpr := bLmT 0 kNat fun y d => y d
def lorCombFn : KExpr :=
  bLmT 0 kNat fun a d => bLmT d kNat fun b d => kSub (kAdd (a d) (b d)) (kMul (a d) (b d))

def xorBaseFn : KExpr := bLmT 0 kNat fun y d => y d
def xorCombFn : KExpr :=
  bLmT 0 kNat fun a d => bLmT d kNat fun b d => kMod (kAdd (a d) (b d)) kTwo

def natLandDefn : Declaration .anon :=
  .defnDecl ⟨natLandName, [], natBinTy⟩
    (bLmT 0 kNat fun x d => bLmT d kNat fun y d =>
      kBitFuel landBaseFn landCombFn (x d) (x d) (y d)) .abbrev

def natLorDefn : Declaration .anon :=
  .defnDecl ⟨natLorName, [], natBinTy⟩
    (bLmT 0 kNat fun x d => bLmT d kNat fun y d =>
      kBitFuel lorBaseFn lorCombFn (x d) (x d) (y d)) .abbrev

def natXorDefn : Declaration .anon :=
  .defnDecl ⟨natXorName, [], natBinTy⟩
    (bLmT 0 kNat fun x d => bLmT d kNat fun y d =>
      kBitFuel xorBaseFn xorCombFn (x d) (x d) (y d)) .abbrev

/-- `∀ f n, ble (divFuel f n 2) n = true` and `∀ k, ble (div (succ k) 2) k = true`. -/
def divTwoLeTy : KExpr :=
  bPiP 0 kNat fun k d => kEq1 kBool (kBle (kDiv (kSucc (k d)) kTwo) (k d)) kTrue

def divTwoLeProof (bleTrans bleSuccSelf : BVar) (d : Nat) : KExpr :=
  let aux : KExpr :=
    bLmP d kNat fun f d =>
      kNatRec lvl0
        (bLmT d kNat fun f d => bPiP d kNat fun n d =>
          kEq1 kBool (kBle (kDivFuel (f d) (n d) kTwo) (n d)) kTrue)
        (bLmP d kNat fun n _ => kRefl1 kBool kTrue)
        (bLmP d kNat fun f' d =>
          bLmP d (bPiP d kNat fun n d =>
            kEq1 kBool (kBle (kDivFuel (f' d) (n d) kTwo) (n d)) kTrue) fun ih d =>
            bLmP d kNat fun n d =>
              kNatRec lvl0
                (bLmT d kNat fun n d =>
                  kEq1 kBool (kBle (kDivFuel (kSucc (f' d)) (n d) kTwo) (n d)) kTrue)
                (kRefl1 kBool kTrue)
                (bLmP d kNat fun n1 d =>
                  bLmP d (kEq1 kBool (kBle (kDivFuel (kSucc (f' d)) (n1 d) kTwo) (n1 d)) kTrue) fun _ d =>
                    kNatRec lvl0
                      (bLmT d kNat fun n1 d =>
                        kEq1 kBool (kBle (kDivFuel (kSucc (f' d)) (kSucc (n1 d)) kTwo) (kSucc (n1 d))) kTrue)
                      (kRefl1 kBool kTrue)
                      (bLmP d kNat fun n' d =>
                        bLmP d (kEq1 kBool (kBle (kDivFuel (kSucc (f' d)) (kSucc (n' d)) kTwo) (kSucc (n' d))) kTrue) fun _ d =>
                          apN (bleTrans d)
                            [kDivFuel (f' d) (n' d) kTwo, n' d, kSucc (n' d),
                             ap (ih d) (n' d), ap (bleSuccSelf d) (n' d)])
                      (n1 d))
                (n d))
        (f d)
  bLmP d kNat fun k d =>
    kNatRec lvl0
      (bLmT d kNat fun k d => kEq1 kBool (kBle (kDiv (kSucc (k d)) kTwo) (k d)) kTrue)
      (kRefl1 kBool kTrue)
      (bLmP d kNat fun k' d =>
        bLmP d (kEq1 kBool (kBle (kDiv (kSucc (k' d)) kTwo) (k' d)) kTrue) fun _ d =>
          ap2 (aux.liftLooseBVars 3 0) (kSucc (kSucc (k' d))) (k' d))
      (k d)

/-- Generic base cert for `bitFuel base comb`. -/
def bitBaseCert (base comb : KExpr) : KExpr :=
  bLmP 0 kNat fun x d => bLmP d kNat fun y d =>
    kNatRec lvl0
      (bLmT d kNat fun x d =>
        bPiP d (kEq1 kBool (kBle kOne (x d)) kFalse) fun _ d =>
          kEq1 kNat (kBitFuel base comb (x d) (x d) (y d)) (ap base (y d)))
      (bLmP d (kEq1 kBool (kBle kOne kZero) kFalse) fun _ d => kRefl1 kNat (ap base (y d)))
      (bLmP d kNat fun k d =>
        bLmP d (bPiP d (kEq1 kBool (kBle kOne (k d)) kFalse) fun _ d =>
          kEq1 kNat (kBitFuel base comb (k d) (k d) (y d)) (ap base (y d))) fun _ d =>
          bLmP d (kEq1 kBool (kBle kOne (kSucc (k d))) kFalse) fun h d =>
            kBoolTF (kEq1 kNat (kBitFuel base comb (kSucc (k d)) (kSucc (k d)) (y d))
              (ap base (y d))) (h d))
      (x d)

/-- `∀ f1 f2 x y, ble x f1 = true → ble x f2 = true → bitFuel b c f1 x y = bitFuel b c f2 x y`. -/
def bitFuelAgreeProof (base comb : KExpr) (bleTrans divTwoLe : BVar) (d : Nat) : KExpr :=
  bLmP d kNat fun f1 d =>
    kNatRec lvl0
      (bLmT d kNat fun f1 d => bPiP d kNat fun f2 d => bPiP d kNat fun x d => bPiP d kNat fun y d =>
        bPiP d (kEq1 kBool (kBle (x d) (f1 d)) kTrue) fun _ d =>
          bPiP d (kEq1 kBool (kBle (x d) (f2 d)) kTrue) fun _ d =>
            kEq1 kNat (kBitFuel base comb (f1 d) (x d) (y d))
              (kBitFuel base comb (f2 d) (x d) (y d)))
      (bLmP d kNat fun f2 d => bLmP d kNat fun x d =>
        kNatRec lvl0
          (bLmT d kNat fun x d => bPiP d kNat fun y d =>
            bPiP d (kEq1 kBool (kBle (x d) kZero) kTrue) fun _ d =>
              bPiP d (kEq1 kBool (kBle (x d) (f2 d)) kTrue) fun _ d =>
                kEq1 kNat (kBitFuel base comb kZero (x d) (y d))
                  (kBitFuel base comb (f2 d) (x d) (y d)))
          (bLmP d kNat fun y d =>
            bLmP d (kEq1 kBool (kBle kZero kZero) kTrue) fun _ d =>
              bLmP d (kEq1 kBool (kBle kZero (f2 d)) kTrue) fun _ d =>
                kNatRec lvl0
                  (bLmT d kNat fun f2 d =>
                    kEq1 kNat (ap base (y d)) (kBitFuel base comb (f2 d) kZero (y d)))
                  (kRefl1 kNat (ap base (y d)))
                  (bLmP d kNat fun f2' d =>
                    bLmP d (kEq1 kNat (ap base (y d)) (kBitFuel base comb (f2' d) kZero (y d))) fun _ d =>
                      kRefl1 kNat (ap base (y d)))
                  (f2 d))
          (bLmP d kNat fun x' d =>
            bLmP d (bPiP d kNat fun y d =>
              bPiP d (kEq1 kBool (kBle (x' d) kZero) kTrue) fun _ d =>
                bPiP d (kEq1 kBool (kBle (x' d) (f2 d)) kTrue) fun _ d =>
                  kEq1 kNat (kBitFuel base comb kZero (x' d) (y d))
                    (kBitFuel base comb (f2 d) (x' d) (y d))) fun _ d =>
              bLmP d kNat fun y d =>
                bLmP d (kEq1 kBool (kBle (kSucc (x' d)) kZero) kTrue) fun hxf1 d =>
                  bLmP d (kEq1 kBool (kBle (kSucc (x' d)) (f2 d)) kTrue) fun _ d =>
                    kBoolFT (kEq1 kNat (kBitFuel base comb kZero (kSucc (x' d)) (y d))
                      (kBitFuel base comb (f2 d) (kSucc (x' d)) (y d))) (hxf1 d))
          (x d))
      (bLmP d kNat fun f1' d =>
        bLmP d (bPiP d kNat fun f2 d => bPiP d kNat fun x d => bPiP d kNat fun y d =>
          bPiP d (kEq1 kBool (kBle (x d) (f1' d)) kTrue) fun _ d =>
            bPiP d (kEq1 kBool (kBle (x d) (f2 d)) kTrue) fun _ d =>
              kEq1 kNat (kBitFuel base comb (f1' d) (x d) (y d))
                (kBitFuel base comb (f2 d) (x d) (y d))) fun ih d =>
        bLmP d kNat fun f2 d =>
          kNatRec lvl0
            (bLmT d kNat fun f2 d => bPiP d kNat fun x d => bPiP d kNat fun y d =>
              bPiP d (kEq1 kBool (kBle (x d) (kSucc (f1' d))) kTrue) fun _ d =>
                bPiP d (kEq1 kBool (kBle (x d) (f2 d)) kTrue) fun _ d =>
                  kEq1 kNat (kBitFuel base comb (kSucc (f1' d)) (x d) (y d))
                    (kBitFuel base comb (f2 d) (x d) (y d)))
            (bLmP d kNat fun x d =>
              kNatRec lvl0
                (bLmT d kNat fun x d => bPiP d kNat fun y d =>
                  bPiP d (kEq1 kBool (kBle (x d) (kSucc (f1' d))) kTrue) fun _ d =>
                    bPiP d (kEq1 kBool (kBle (x d) kZero) kTrue) fun _ d =>
                      kEq1 kNat (kBitFuel base comb (kSucc (f1' d)) (x d) (y d))
                        (kBitFuel base comb kZero (x d) (y d)))
                (bLmP d kNat fun y d =>
                  bLmP d (kEq1 kBool (kBle kZero (kSucc (f1' d))) kTrue) fun _ d =>
                    bLmP d (kEq1 kBool (kBle kZero kZero) kTrue) fun _ d => kRefl1 kNat (ap base (y d)))
                (bLmP d kNat fun x' d =>
                  bLmP d (bPiP d kNat fun y d =>
                    bPiP d (kEq1 kBool (kBle (x' d) (kSucc (f1' d))) kTrue) fun _ d =>
                      bPiP d (kEq1 kBool (kBle (x' d) kZero) kTrue) fun _ d =>
                        kEq1 kNat (kBitFuel base comb (kSucc (f1' d)) (x' d) (y d))
                          (kBitFuel base comb kZero (x' d) (y d))) fun _ d =>
                    bLmP d kNat fun y d =>
                      bLmP d (kEq1 kBool (kBle (kSucc (x' d)) (kSucc (f1' d))) kTrue) fun _ d =>
                        bLmP d (kEq1 kBool (kBle (kSucc (x' d)) kZero) kTrue) fun hxf2 d =>
                          kBoolFT (kEq1 kNat (kBitFuel base comb (kSucc (f1' d)) (kSucc (x' d)) (y d))
                            (kBitFuel base comb kZero (kSucc (x' d)) (y d))) (hxf2 d))
                (x d))
            (bLmP d kNat fun f2' d =>
              bLmP d (bPiP d kNat fun x d => bPiP d kNat fun y d =>
                bPiP d (kEq1 kBool (kBle (x d) (kSucc (f1' d))) kTrue) fun _ d =>
                  bPiP d (kEq1 kBool (kBle (x d) (f2' d)) kTrue) fun _ d =>
                    kEq1 kNat (kBitFuel base comb (kSucc (f1' d)) (x d) (y d))
                      (kBitFuel base comb (f2' d) (x d) (y d))) fun _ d =>
                bLmP d kNat fun x d =>
                  kNatRec lvl0
                    (bLmT d kNat fun x d => bPiP d kNat fun y d =>
                      bPiP d (kEq1 kBool (kBle (x d) (kSucc (f1' d))) kTrue) fun _ d =>
                        bPiP d (kEq1 kBool (kBle (x d) (kSucc (f2' d))) kTrue) fun _ d =>
                          kEq1 kNat (kBitFuel base comb (kSucc (f1' d)) (x d) (y d))
                            (kBitFuel base comb (kSucc (f2' d)) (x d) (y d)))
                    (bLmP d kNat fun y d =>
                      bLmP d (kEq1 kBool (kBle kZero (kSucc (f1' d))) kTrue) fun _ d =>
                        bLmP d (kEq1 kBool (kBle kZero (kSucc (f2' d))) kTrue) fun _ d =>
                          kRefl1 kNat (ap base (y d)))
                    (bLmP d kNat fun x' d =>
                      bLmP d (bPiP d kNat fun y d =>
                        bPiP d (kEq1 kBool (kBle (x' d) (kSucc (f1' d))) kTrue) fun _ d =>
                          bPiP d (kEq1 kBool (kBle (x' d) (kSucc (f2' d))) kTrue) fun _ d =>
                            kEq1 kNat (kBitFuel base comb (kSucc (f1' d)) (x' d) (y d))
                              (kBitFuel base comb (kSucc (f2' d)) (x' d) (y d))) fun _ d =>
                        bLmP d kNat fun y d =>
                          bLmP d (kEq1 kBool (kBle (kSucc (x' d)) (kSucc (f1' d))) kTrue) fun hxf1 d =>
                            bLmP d (kEq1 kBool (kBle (kSucc (x' d)) (kSucc (f2' d))) kTrue) fun hxf2 d =>
                              kEqCongrArg lvl1 lvl1 kNat kNat
                                (bLmT d kNat fun r d =>
                                  kAdd (kMul kTwo (r d))
                                    (ap2 comb (kMod (kSucc (x' d)) kTwo) (kMod (y d) kTwo)))
                                (kBitFuel base comb (f1' d) (kDiv (kSucc (x' d)) kTwo) (kDiv (y d) kTwo))
                                (kBitFuel base comb (f2' d) (kDiv (kSucc (x' d)) kTwo) (kDiv (y d) kTwo))
                                (apN (ih d)
                                  [f2' d, kDiv (kSucc (x' d)) kTwo, kDiv (y d) kTwo,
                                   apN (bleTrans d)
                                     [kDiv (kSucc (x' d)) kTwo, x' d, f1' d,
                                      ap (divTwoLe d) (x' d), hxf1 d],
                                   apN (bleTrans d)
                                     [kDiv (kSucc (x' d)) kTwo, x' d, f2' d,
                                      ap (divTwoLe d) (x' d), hxf2 d]]))
                    (x d))
            (f2 d))
      (f1 d)

/-- Generic rec cert for `bitFuel base comb`. -/
def bitRecCert (base comb : KExpr) : KExpr :=
  ap (bLmP 0 bleReflTy fun bleRefl d =>
    ap (bLmP d bleTransTy fun bleTrans d =>
      ap (bLmP d bleSuccSelfTy fun bleSuccSelf d =>
        ap (bLmP d divTwoLeTy fun divTwoLe d =>
          bLmP d kNat fun x d => bLmP d kNat fun y d =>
            kNatRec lvl0
              (bLmT d kNat fun x d =>
                bPiP d (kEq1 kBool (kBle kOne (x d)) kTrue) fun _ d =>
                  kEq1 kNat (kBitFuel base comb (x d) (x d) (y d))
                    (kAdd (kMul kTwo (kBitFuel base comb (kDiv (x d) kTwo) (kDiv (x d) kTwo) (kDiv (y d) kTwo)))
                      (ap2 comb (kMod (x d) kTwo) (kMod (y d) kTwo))))
              (bLmP d (kEq1 kBool (kBle kOne kZero) kTrue) fun h d =>
                kBoolFT (kEq1 kNat (kBitFuel base comb kZero kZero (y d))
                  (kAdd (kMul kTwo (kBitFuel base comb (kDiv kZero kTwo) (kDiv kZero kTwo) (kDiv (y d) kTwo)))
                    (ap2 comb (kMod kZero kTwo) (kMod (y d) kTwo)))) (h d))
              (bLmP d kNat fun k d =>
                bLmP d (bPiP d (kEq1 kBool (kBle kOne (k d)) kTrue) fun _ d =>
                  kEq1 kNat (kBitFuel base comb (k d) (k d) (y d))
                    (kAdd (kMul kTwo (kBitFuel base comb (kDiv (k d) kTwo) (kDiv (k d) kTwo) (kDiv (y d) kTwo)))
                      (ap2 comb (kMod (k d) kTwo) (kMod (y d) kTwo)))) fun _ d =>
                  bLmP d (kEq1 kBool (kBle kOne (kSucc (k d))) kTrue) fun _ d =>
                    kEqCongrArg lvl1 lvl1 kNat kNat
                      (bLmT d kNat fun r d =>
                        kAdd (kMul kTwo (r d)) (ap2 comb (kMod (kSucc (k d)) kTwo) (kMod (y d) kTwo)))
                      (kBitFuel base comb (k d) (kDiv (kSucc (k d)) kTwo) (kDiv (y d) kTwo))
                      (kBitFuel base comb (kDiv (kSucc (k d)) kTwo) (kDiv (kSucc (k d)) kTwo) (kDiv (y d) kTwo))
                      (apN (bitFuelAgreeProof base comb bleTrans divTwoLe d)
                        [k d, kDiv (kSucc (k d)) kTwo, kDiv (kSucc (k d)) kTwo, kDiv (y d) kTwo,
                         ap (divTwoLe d) (k d), ap (bleRefl d) (kDiv (kSucc (k d)) kTwo)]))
              (x d))
        (divTwoLeProof bleTrans bleSuccSelf d))
      bleSuccSelfProof)
    bleTransProof)
  bleReflProof

def chunk5a : List (Declaration .anon) := [bitFuelDefn, natLandDefn]
def chunk5b : List (Declaration .anon) := [natLorDefn]
def chunk5c : List (Declaration .anon) := [natXorDefn]

/-! ## Evidence list for all 15 certified `Nat` operations -/

def wfEvKey (r : Role) (i : UInt8) : KKey := .id (synthAddr 0x41 (r.idx.toUInt8 * 4 + i))

def synthEvidences : Evidences .anon :=
  [(.natPred, [.defeq, .defeq]),
   (.natAdd, [.defeq, .defeq]),
   (.natSub, [.defeq, .defeq]),
   (.natMul, [.defeq, .defeq]),
   (.natPow, [.defeq, .defeq]),
   (.natBeq, [.defeq, .defeq, .defeq, .defeq]),
   (.natBle, [.defeq, .defeq, .defeq]),
   (.natDiv, [.proof (wfEvKey .natDiv 0, divRecCert),
              .proof (wfEvKey .natDiv 1, divBaseGtCert),
              .proof (wfEvKey .natDiv 2, divBaseZeroCert)]),
   (.natMod, [.proof (wfEvKey .natMod 0, modRecCert),
              .proof (wfEvKey .natMod 1, modBaseGtCert),
              .proof (wfEvKey .natMod 2, modBaseZeroCert)]),
   (.natGcd, [.proof (wfEvKey .natGcd 0, gcdRecCert),
              .proof (wfEvKey .natGcd 1, gcdBaseCert)]),
   (.natLand, [.proof (wfEvKey .natLand 0, bitRecCert landBaseFn landCombFn),
               .proof (wfEvKey .natLand 1, bitBaseCert landBaseFn landCombFn)]),
   (.natLor, [.proof (wfEvKey .natLor 0, bitRecCert lorBaseFn lorCombFn),
              .proof (wfEvKey .natLor 1, bitBaseCert lorBaseFn lorCombFn)]),
   (.natXor, [.proof (wfEvKey .natXor 0, bitRecCert xorBaseFn xorCombFn),
              .proof (wfEvKey .natXor 1, bitBaseCert xorBaseFn xorCombFn)]),
   (.natShiftLeft, [.proof (wfEvKey .natShiftLeft 0, shiftLeftRecCert),
                    .proof (wfEvKey .natShiftLeft 1, shiftLeftBaseCert)]),
   (.natShiftRight, [.proof (wfEvKey .natShiftRight 0, shiftRightRecCert),
                     .proof (wfEvKey .natShiftRight 1, shiftRightBaseCert)])]

/-! ## Chunk 6: `Decidable`, `ite`, `mkDec`, and `Nat` decision procedures -/

def decidableDecideDefn : Declaration .anon :=
  .defnDecl ⟨.role .decidableDecide, [], exactRoleTy .decidableDecide⟩
    (bLmT 0 kProp fun p d => bLmT d (kDec (p d)) fun h d =>
      kDecRec lvl1 (p d) (bLmT d (kDec (p d)) fun _ _ => kBool)
        (bLmT d (kNot (p d)) fun _ _ => kFalse)
        (bLmT d (p d) fun _ _ => kTrue) (h d)) .abbrev

def decideExtCertDecl : Declaration .anon :=
  .thmDecl ⟨decideExtCertKey, [], exactEqnStmt .decidableDecide 2⟩
    (bLmP 0 kProp fun p d => bLmP d (kDec (p d)) fun a d =>
      kDecRec lvl0 (p d)
        (bLmT d (kDec (p d)) fun a d => bPiP d (kDec (p d)) fun b d =>
          bPiP d (kEq1 kBool (kDecide (p d) (a d)) (kDecide (p d) (b d))) fun _ d =>
            kEq1 (kDec (p d)) (a d) (b d))
        (bLmP d (kNot (p d)) fun ha d => bLmP d (kDec (p d)) fun b d =>
          kDecRec lvl0 (p d)
            (bLmT d (kDec (p d)) fun b d =>
              bPiP d (kEq1 kBool kFalse (kDecide (p d) (b d))) fun _ d =>
                kEq1 (kDec (p d)) (kIsFalse (p d) (ha d)) (b d))
            (bLmP d (kNot (p d)) fun hb d =>
              bLmP d (kEq1 kBool kFalse kFalse) fun _ d =>
                kRefl1 (kDec (p d)) (kIsFalse (p d) (ha d)))
            (bLmP d (p d) fun hb d =>
              bLmP d (kEq1 kBool kFalse kTrue) fun h d =>
                kBoolFT (kEq1 (kDec (p d)) (kIsFalse (p d) (ha d)) (kIsTrue (p d) (hb d))) (h d))
            (b d))
        (bLmP d (p d) fun ha d => bLmP d (kDec (p d)) fun b d =>
          kDecRec lvl0 (p d)
            (bLmT d (kDec (p d)) fun b d =>
              bPiP d (kEq1 kBool kTrue (kDecide (p d) (b d))) fun _ d =>
                kEq1 (kDec (p d)) (kIsTrue (p d) (ha d)) (b d))
            (bLmP d (kNot (p d)) fun hb d =>
              bLmP d (kEq1 kBool kTrue kFalse) fun h d =>
                kBoolTF (kEq1 (kDec (p d)) (kIsTrue (p d) (ha d)) (kIsFalse (p d) (hb d))) (h d))
            (bLmP d (p d) fun hb d =>
              bLmP d (kEq1 kBool kTrue kTrue) fun _ d =>
                kRefl1 (kDec (p d)) (kIsTrue (p d) (ha d)))
            (b d))
        (a d))

def ofDecideEqTrueDefn : Declaration .anon :=
  .defnDecl ⟨.role .ofDecideEqTrue, [], exactRoleTy .ofDecideEqTrue⟩
    (bLmP 0 kProp fun p d => bLmP d (kDec (p d)) fun inst d =>
      kDecRec lvl0 (p d)
        (bLmT d (kDec (p d)) fun inst d =>
          bPiP d (kEq1 kBool (kDecide (p d) (inst d)) kTrue) fun _ d => p d)
        (bLmP d (kNot (p d)) fun _ d => bLmP d (kEq1 kBool kFalse kTrue) fun h d =>
          kFalseRec lvl0 (bLmT d kFalseP fun _ d => p d) (kBoolFT kFalseP (h d)))
        (bLmP d (p d) fun hp d => bLmP d (kEq1 kBool kTrue kTrue) fun _ d => hp d)
        (inst d)) .abbrev

def ofDecideEqFalseDefn : Declaration .anon :=
  .defnDecl ⟨.role .ofDecideEqFalse, [], exactRoleTy .ofDecideEqFalse⟩
    (bLmP 0 kProp fun p d => bLmP d (kDec (p d)) fun inst d =>
      kDecRec lvl0 (p d)
        (bLmT d (kDec (p d)) fun inst d =>
          bPiP d (kEq1 kBool (kDecide (p d) (inst d)) kFalse) fun _ d => kNot (p d))
        (bLmP d (kNot (p d)) fun hnp d => bLmP d (kEq1 kBool kFalse kFalse) fun _ d => hnp d)
        (bLmP d (p d) fun _ d => bLmP d (kEq1 kBool kTrue kFalse) fun h d =>
          kFalseRec lvl0 (bLmT d kFalseP fun _ d => kNot (p d)) (kBoolTF kFalseP (h d)))
        (inst d)) .abbrev

def iteDefn : Declaration .anon :=
  .defnDecl ⟨.role .ifThenElse, [0], exactRoleTy .ifThenElse⟩
    (bLmU 0 0 (.sort lvlU0) fun α d =>
      bLmU 0 d kProp fun c d =>
        bLmU 0 d (kDec (c d)) fun h d =>
          bLmU 0 d (α d) fun t d =>
            bLmU 0 d (α d) fun e d =>
              kDecRec lvlU0 (c d) (bLmT d (kDec (c d)) fun _ d => α d)
                (bLmU 0 d (kNot (c d)) fun _ d => e d)
                (bLmU 0 d (c d) fun _ d => t d)
                (h d)) .abbrev

/-- Build `Decidable p` from a boolean `b` with soundness and completeness proofs. -/
def mkDecDefn : Declaration .anon :=
  .defnDecl ⟨mkDecKey, [],
    bPiT 0 kProp fun p d => bPiT d kBool fun b d =>
      bPiT d (bPiP d (kEq1 kBool (b d) kTrue) fun _ d => p d) fun _ d =>
        bPiT d (bPiP d (kEq1 kBool (b d) kFalse) fun _ d => kNot (p d)) fun _ d => kDec (p d)⟩
    (bLmT 0 kProp fun p d => bLmT d kBool fun b d =>
      kBoolRec lvl1
        (bLmT d kBool fun b d =>
          bPiT d (bPiP d (kEq1 kBool (b d) kTrue) fun _ d => p d) fun _ d =>
            bPiT d (bPiP d (kEq1 kBool (b d) kFalse) fun _ d => kNot (p d)) fun _ d => kDec (p d))
        (bLmT d (bPiP d (kEq1 kBool kFalse kTrue) fun _ d => p d) fun _ d =>
          bLmT d (bPiP d (kEq1 kBool kFalse kFalse) fun _ d => kNot (p d)) fun hf d =>
            kIsFalse (p d) (ap (hf d) (kRefl1 kBool kFalse)))
        (bLmT d (bPiP d (kEq1 kBool kTrue kTrue) fun _ d => p d) fun ht d =>
          bLmT d (bPiP d (kEq1 kBool kTrue kFalse) fun _ d => kNot (p d)) fun _ d =>
            kIsTrue (p d) (ap (ht d) (kRefl1 kBool kTrue)))
        (b d)) .abbrev

def kMkDec (p b ht hf : KExpr) : KExpr := apN (kC mkDecKey) [p, b, ht, hf]

/-- `∀ p b ht hf, decide p (mkDec p b ht hf) = b`. -/
def decideMkDecDecl : Declaration .anon :=
  .thmDecl ⟨decideMkDecKey, [],
    bPiP 0 kProp fun p d => bPiP d kBool fun b d =>
      bPiP d (bPiP d (kEq1 kBool (b d) kTrue) fun _ d => p d) fun ht d =>
        bPiP d (bPiP d (kEq1 kBool (b d) kFalse) fun _ d => kNot (p d)) fun hf d =>
          kEq1 kBool (kDecide (p d) (kMkDec (p d) (b d) (ht d) (hf d))) (b d)⟩
    (bLmP 0 kProp fun p d => bLmP d kBool fun b d =>
      kBoolRec lvl0
        (bLmT d kBool fun b d =>
          bPiP d (bPiP d (kEq1 kBool (b d) kTrue) fun _ d => p d) fun ht d =>
            bPiP d (bPiP d (kEq1 kBool (b d) kFalse) fun _ d => kNot (p d)) fun hf d =>
              kEq1 kBool (kDecide (p d) (kMkDec (p d) (b d) (ht d) (hf d))) (b d))
        (bLmP d (bPiP d (kEq1 kBool kFalse kTrue) fun _ d => p d) fun _ d =>
          bLmP d (bPiP d (kEq1 kBool kFalse kFalse) fun _ d => kNot (p d)) fun _ _ =>
            kRefl1 kBool kFalse)
        (bLmP d (bPiP d (kEq1 kBool kTrue kTrue) fun _ d => p d) fun _ d =>
          bLmP d (bPiP d (kEq1 kBool kTrue kFalse) fun _ d => kNot (p d)) fun _ _ =>
            kRefl1 kBool kTrue)
        (b d))

/-- `∀ n, beq n n = true`. -/
def natBeqReflDecl : Declaration .anon :=
  .thmDecl ⟨natBeqReflKey, [], bPiP 0 kNat fun n d => kEq1 kBool (kBeq (n d) (n d)) kTrue⟩
    (bLmP 0 kNat fun n d =>
      kNatRec lvl0 (bLmT d kNat fun n d => kEq1 kBool (kBeq (n d) (n d)) kTrue)
        (kRefl1 kBool kTrue)
        (bLmP d kNat fun k d => bLmP d (kEq1 kBool (kBeq (k d) (k d)) kTrue) fun ih d => ih d)
        (n d))

/-- `∀ x y, beq x y = true → x = y`. -/
def natBeqSoundDecl : Declaration .anon :=
  .thmDecl ⟨natBeqSoundKey, [],
    bPiP 0 kNat fun x d => bPiP d kNat fun y d =>
      bPiP d (kEq1 kBool (kBeq (x d) (y d)) kTrue) fun _ d => kEq1 kNat (x d) (y d)⟩
    (bLmP 0 kNat fun x d =>
      kNatRec lvl0
        (bLmT d kNat fun x d => bPiP d kNat fun y d =>
          bPiP d (kEq1 kBool (kBeq (x d) (y d)) kTrue) fun _ d => kEq1 kNat (x d) (y d))
        (bLmP d kNat fun y d =>
          kNatRec lvl0
            (bLmT d kNat fun y d =>
              bPiP d (kEq1 kBool (kBeq kZero (y d)) kTrue) fun _ d => kEq1 kNat kZero (y d))
            (bLmP d (kEq1 kBool kTrue kTrue) fun _ _ => kRefl1 kNat kZero)
            (bLmP d kNat fun y' d =>
              bLmP d (bPiP d (kEq1 kBool (kBeq kZero (y' d)) kTrue) fun _ d => kEq1 kNat kZero (y' d)) fun _ d =>
                bLmP d (kEq1 kBool kFalse kTrue) fun h d =>
                  kBoolFT (kEq1 kNat kZero (kSucc (y' d))) (h d))
            (y d))
        (bLmP d kNat fun x' d =>
          bLmP d (bPiP d kNat fun y d =>
            bPiP d (kEq1 kBool (kBeq (x' d) (y d)) kTrue) fun _ d => kEq1 kNat (x' d) (y d)) fun ih d =>
            bLmP d kNat fun y d =>
              kNatRec lvl0
                (bLmT d kNat fun y d =>
                  bPiP d (kEq1 kBool (kBeq (kSucc (x' d)) (y d)) kTrue) fun _ d =>
                    kEq1 kNat (kSucc (x' d)) (y d))
                (bLmP d (kEq1 kBool kFalse kTrue) fun h d =>
                  kBoolFT (kEq1 kNat (kSucc (x' d)) kZero) (h d))
                (bLmP d kNat fun y' d =>
                  bLmP d (bPiP d (kEq1 kBool (kBeq (kSucc (x' d)) (y' d)) kTrue) fun _ d =>
                    kEq1 kNat (kSucc (x' d)) (y' d)) fun _ d =>
                    bLmP d (kEq1 kBool (kBeq (x' d) (y' d)) kTrue) fun h d =>
                      kEqCongrArg lvl1 lvl1 kNat kNat (kC natSuccName) (x' d) (y' d)
                        (ap2 (ih d) (y' d) (h d)))
                (y d))
        (x d))

/-- Helper: completeness `b = false → x ≠ y` from `reflX : ∀ d, f (x d) (x d) = true`. -/
def completeFromRefl (d : Nat) (α : KExpr) (f : KExpr) (x y : BVar) (reflX : Nat → KExpr) : KExpr :=
  bLmP d (kEq1 kBool (ap2 f (x d) (y d)) kFalse) fun hf d =>
    bLmP d (kEq1 α (x d) (y d)) fun heq d =>
      kBoolTF kFalseP
        (kEqTrans lvl1 kBool kTrue (ap2 f (x d) (x d)) kFalse
          (kEqSymm lvl1 kBool (ap2 f (x d) (x d)) kTrue (reflX d))
          (kEqSubst d lvl1 α (y d) (x d)
            (kEqSymm lvl1 α (x d) (y d) (heq d)) (hf d)
            (fun z d => kEq1 kBool (ap2 f (x d) (z d)) kFalse)))

def natDecEqDefn : Declaration .anon :=
  .defnDecl ⟨.role .natDecEq, [], exactRoleTy .natDecEq⟩
    (bLmT 0 kNat fun x d => bLmT d kNat fun y d =>
      kMkDec (kEq1 kNat (x d) (y d)) (kBeq (x d) (y d))
        (ap2 (kC natBeqSoundKey) (x d) (y d))
        (completeFromRefl d kNat (kC natBeqName) x y (fun d => ap (kC natBeqReflKey) (x d))))
    .abbrev

def natDecEqCertDecl : Declaration .anon :=
  .thmDecl ⟨natDecEqCertKey, [], exactEqnStmt .natDecEq 0⟩
    (bLmP 0 kNat fun x d => bLmP d kNat fun y d =>
      apN (kC decideMkDecKey)
        [kEq1 kNat (x d) (y d), kBeq (x d) (y d),
         ap2 (kC natBeqSoundKey) (x d) (y d),
         completeFromRefl d kNat (kC natBeqName) x y (fun d => ap (kC natBeqReflKey) (x d))])

/-- Helper: `b = false → ¬ (b = true)`. -/
def eqTrueComplete (d : Nat) (b : Nat → KExpr) : KExpr :=
  bLmP d (kEq1 kBool (b d) kFalse) fun hf d =>
    bLmP d (kEq1 kBool (b d) kTrue) fun ht d =>
      kBoolTF kFalseP
        (kEqTrans lvl1 kBool kTrue (b d) kFalse (kEqSymm lvl1 kBool (b d) kTrue (ht d)) (hf d))

def natDecLeDefn : Declaration .anon :=
  .defnDecl ⟨.role .natDecLe, [], exactRoleTy .natDecLe⟩
    (bLmT 0 kNat fun x d => bLmT d kNat fun y d =>
      kMkDec (ap2 (kR .natLe) (x d) (y d)) (kBle (x d) (y d))
        (bLmP d (kEq1 kBool (kBle (x d) (y d)) kTrue) fun h d => h d)
        (eqTrueComplete d (fun d => kBle (x d) (y d)))) .abbrev

def natDecLeCertDecl : Declaration .anon :=
  .thmDecl ⟨natDecLeCertKey, [], exactEqnStmt .natDecLe 0⟩
    (bLmP 0 kNat fun x d => bLmP d kNat fun y d =>
      apN (kC decideMkDecKey)
        [ap2 (kR .natLe) (x d) (y d), kBle (x d) (y d),
         bLmP d (kEq1 kBool (kBle (x d) (y d)) kTrue) fun h d => h d,
         eqTrueComplete d (fun d => kBle (x d) (y d))])

def natDecLtDefn : Declaration .anon :=
  .defnDecl ⟨.role .natDecLt, [], exactRoleTy .natDecLt⟩
    (bLmT 0 kNat fun x d => bLmT d kNat fun y d => ap2 (kR .natDecLe) (kSucc (x d)) (y d))
    .abbrev

def chunk6a : List (Declaration .anon) :=
  [decidableDecideDefn, decideExtCertDecl, ofDecideEqTrueDefn, ofDecideEqFalseDefn,
   iteDefn, mkDecDefn, decideMkDecDecl]

def chunk6b : List (Declaration .anon) :=
  [natBeqReflDecl, natBeqSoundDecl,
   natDecEqDefn, natDecEqCertDecl, natDecLeDefn, natDecLeCertDecl, natDecLtDefn]

/-! ## Chunk 7: `Int` arithmetic operations and certificates -/

def intLeBoolDefn : Declaration .anon :=
  .defnDecl ⟨intLeBoolKey, [], bPiT 0 kInt fun _ d => bPiT d kInt fun _ _ => kBool⟩
    (bLmT 0 kInt fun a d => bLmT d kInt fun b d =>
      kIntRec lvl1 (bLmT d kInt fun _ _ => kBool)
        (bLmT d kNat fun x d =>
          kIntRec lvl1 (bLmT d kInt fun _ _ => kBool)
            (bLmT d kNat fun y d => kBle (x d) (y d))
            (bLmT d kNat fun _ _ => kFalse) (b d))
        (bLmT d kNat fun x d =>
          kIntRec lvl1 (bLmT d kInt fun _ _ => kBool)
            (bLmT d kNat fun _ _ => kTrue)
            (bLmT d kNat fun y d => kBle (y d) (x d)) (b d))
        (a d)) .abbrev

def intLeDefn : Declaration .anon :=
  .defnDecl ⟨.role .intLe, [], exactRoleTy .intLe⟩
    (bLmT 0 kInt fun a d => bLmT d kInt fun b d =>
      kEq1 kBool (ap2 (kC intLeBoolKey) (a d) (b d)) kTrue) .abbrev

def intNegOfNatDefn : Declaration .anon :=
  .defnDecl ⟨.role .intNegOfNat, [], exactRoleTy .intNegOfNat⟩
    (bLmT 0 kNat fun n d =>
      kNatRec lvl1 (bLmT d kNat fun _ _ => kInt) (kOfNat kZero)
        (bLmT d kNat fun k d => bLmT d kInt fun _ d => kNegSucc (k d)) (n d)) .abbrev

def intSubNatNatDefn : Declaration .anon :=
  .defnDecl ⟨.role .intSubNatNat, [], exactRoleTy .intSubNatNat⟩
    (bLmT 0 kNat fun x d => bLmT d kNat fun y d =>
      kBoolIf kInt (kNegSucc (kPred (kSub (y d) (x d)))) (kOfNat (kSub (x d) (y d)))
        (kBle (y d) (x d))) .abbrev

def intSubNatNatGeCertDecl : Declaration .anon :=
  .thmDecl ⟨intSubNatNatGeCertKey, [], exactEqnStmt .intSubNatNat 0⟩
    (bLmP 0 kNat fun x d => bLmP d kNat fun y d =>
      bLmP d (kEq1 kBool (kBle (y d) (x d)) kTrue) fun h d =>
        kEqSubst d lvl1 kBool kTrue (kBle (y d) (x d))
          (kEqSymm lvl1 kBool (kBle (y d) (x d)) kTrue (h d))
          (kRefl1 kInt (kOfNat (kSub (x d) (y d))))
          (fun b d => kEq1 kInt
            (kBoolIf kInt (kNegSucc (kPred (kSub (y d) (x d)))) (kOfNat (kSub (x d) (y d))) (b d))
            (kOfNat (kSub (x d) (y d)))))

def intSubNatNatLtCertDecl : Declaration .anon :=
  .thmDecl ⟨intSubNatNatLtCertKey, [], exactEqnStmt .intSubNatNat 1⟩
    (bLmP 0 kNat fun x d => bLmP d kNat fun y d =>
      bLmP d (kEq1 kBool (kBle (y d) (x d)) kFalse) fun h d =>
        kEqSubst d lvl1 kBool kFalse (kBle (y d) (x d))
          (kEqSymm lvl1 kBool (kBle (y d) (x d)) kFalse (h d))
          (kRefl1 kInt (kNegSucc (kPred (kSub (y d) (x d)))))
          (fun b d => kEq1 kInt
            (kBoolIf kInt (kNegSucc (kPred (kSub (y d) (x d)))) (kOfNat (kSub (x d) (y d))) (b d))
            (kNegSucc (kPred (kSub (y d) (x d))))))

def intNegDefn : Declaration .anon :=
  .defnDecl ⟨.role .intNeg, [], exactRoleTy .intNeg⟩
    (bLmT 0 kInt fun a d =>
      kIntRec lvl1 (bLmT d kInt fun _ _ => kInt)
        (bLmT d kNat fun x d => ap (kR .intNegOfNat) (x d))
        (bLmT d kNat fun x d => kOfNat (kSucc (x d))) (a d)) .abbrev

def intAddDefn : Declaration .anon :=
  .defnDecl ⟨.role .intAdd, [], exactRoleTy .intAdd⟩
    (bLmT 0 kInt fun a d => bLmT d kInt fun b d =>
      kIntRec lvl1 (bLmT d kInt fun _ _ => kInt)
        (bLmT d kNat fun x d =>
          kIntRec lvl1 (bLmT d kInt fun _ _ => kInt)
            (bLmT d kNat fun y d => kOfNat (kAdd (x d) (y d)))
            (bLmT d kNat fun y d => ap2 (kR .intSubNatNat) (x d) (kSucc (y d))) (b d))
        (bLmT d kNat fun x d =>
          kIntRec lvl1 (bLmT d kInt fun _ _ => kInt)
            (bLmT d kNat fun y d => ap2 (kR .intSubNatNat) (y d) (kSucc (x d)))
            (bLmT d kNat fun y d => kNegSucc (kSucc (kAdd (x d) (y d)))) (b d))
        (a d)) .abbrev

def intSubDefn : Declaration .anon :=
  .defnDecl ⟨.role .intSub, [], exactRoleTy .intSub⟩
    (bLmT 0 kInt fun a d => bLmT d kInt fun b d =>
      ap2 (kR .intAdd) (a d) (ap (kR .intNeg) (b d))) .abbrev

def intMulDefn : Declaration .anon :=
  .defnDecl ⟨.role .intMul, [], exactRoleTy .intMul⟩
    (bLmT 0 kInt fun a d => bLmT d kInt fun b d =>
      kIntRec lvl1 (bLmT d kInt fun _ _ => kInt)
        (bLmT d kNat fun x d =>
          kIntRec lvl1 (bLmT d kInt fun _ _ => kInt)
            (bLmT d kNat fun y d => kOfNat (kMul (x d) (y d)))
            (bLmT d kNat fun y d => ap (kR .intNegOfNat) (kMul (x d) (kSucc (y d)))) (b d))
        (bLmT d kNat fun x d =>
          kIntRec lvl1 (bLmT d kInt fun _ _ => kInt)
            (bLmT d kNat fun y d => ap (kR .intNegOfNat) (kMul (kSucc (x d)) (y d)))
            (bLmT d kNat fun y d => kOfNat (kMul (kSucc (x d)) (kSucc (y d)))) (b d))
        (a d)) .abbrev

def intNatAbsDefn : Declaration .anon :=
  .defnDecl ⟨.role .intNatAbs, [], exactRoleTy .intNatAbs⟩
    (bLmT 0 kInt fun a d =>
      kIntRec lvl1 (bLmT d kInt fun _ _ => kNat)
        (bLmT d kNat fun x d => x d)
        (bLmT d kNat fun x d => kSucc (x d)) (a d)) .abbrev

def intEdivDefn : Declaration .anon :=
  .defnDecl ⟨.role .intEdiv, [], exactRoleTy .intEdiv⟩
    (bLmT 0 kInt fun a d => bLmT d kInt fun b d =>
      kIntRec lvl1 (bLmT d kInt fun _ _ => kInt)
        (bLmT d kNat fun x d =>
          kIntRec lvl1 (bLmT d kInt fun _ _ => kInt)
            (bLmT d kNat fun y d => kOfNat (kDiv (x d) (y d)))
            (bLmT d kNat fun y d => ap (kR .intNeg) (kOfNat (kDiv (x d) (kSucc (y d))))) (b d))
        (bLmT d kNat fun x d =>
          kIntRec lvl1 (bLmT d kInt fun _ _ => kInt)
            (bLmT d kNat fun y d =>
              kNatRec lvl1 (bLmT d kNat fun _ _ => kInt) (kOfNat kZero)
                (bLmT d kNat fun y' d => bLmT d kInt fun _ d =>
                  kNegSucc (kDiv (x d) (kSucc (y' d)))) (y d))
            (bLmT d kNat fun y d => kOfNat (kSucc (kDiv (x d) (kSucc (y d))))) (b d))
        (a d)) .abbrev

def intEmodDefn : Declaration .anon :=
  .defnDecl ⟨.role .intEmod, [], exactRoleTy .intEmod⟩
    (bLmT 0 kInt fun a d => bLmT d kInt fun b d =>
      kIntRec lvl1 (bLmT d kInt fun _ _ => kInt)
        (bLmT d kNat fun x d =>
          kIntRec lvl1 (bLmT d kInt fun _ _ => kInt)
            (bLmT d kNat fun y d => kOfNat (kMod (x d) (y d)))
            (bLmT d kNat fun y d => kOfNat (kMod (x d) (kSucc (y d)))) (b d))
        (bLmT d kNat fun x d =>
          kIntRec lvl1 (bLmT d kInt fun _ _ => kInt)
            (bLmT d kNat fun y d => ap2 (kR .intSubNatNat) (y d) (kSucc (kMod (x d) (y d))))
            (bLmT d kNat fun y d =>
              ap2 (kR .intSubNatNat) (kSucc (y d)) (kSucc (kMod (x d) (kSucc (y d))))) (b d))
        (a d)) .abbrev

def intPowDefn : Declaration .anon :=
  .defnDecl ⟨.role .intPow, [], exactRoleTy .intPow⟩
    (bLmT 0 kInt fun a d => bLmT d kNat fun y d =>
      kIntRec lvl1 (bLmT d kInt fun _ _ => kInt)
        (bLmT d kNat fun x d => kOfNat (kPow (x d) (y d)))
        (bLmT d kNat fun x d =>
          kBoolIf kInt
            (ap (kR .intNeg) (kOfNat (kPow (kSucc (x d)) (y d))))
            (kOfNat (kPow (kSucc (x d)) (y d)))
            (kBeq (kMod (y d) kTwo) kZero))
        (a d)) .abbrev

def intPowEvenCertDecl : Declaration .anon :=
  .thmDecl ⟨intPowEvenCertKey, [], exactEqnStmt .intPow 1⟩
    (bLmP 0 kNat fun x d => bLmP d kNat fun y d =>
      bLmP d (kEq1 kBool (kBeq (kMod (y d) kTwo) kZero) kTrue) fun h d =>
        kEqSubst d lvl1 kBool kTrue (kBeq (kMod (y d) kTwo) kZero)
          (kEqSymm lvl1 kBool (kBeq (kMod (y d) kTwo) kZero) kTrue (h d))
          (kRefl1 kInt (kOfNat (kPow (kSucc (x d)) (y d))))
          (fun b d => kEq1 kInt
            (kBoolIf kInt
              (ap (kR .intNeg) (kOfNat (kPow (kSucc (x d)) (y d))))
              (kOfNat (kPow (kSucc (x d)) (y d))) (b d))
            (kOfNat (kPow (kSucc (x d)) (y d)))))

def intPowOddCertDecl : Declaration .anon :=
  .thmDecl ⟨intPowOddCertKey, [], exactEqnStmt .intPow 2⟩
    (bLmP 0 kNat fun x d => bLmP d kNat fun y d =>
      bLmP d (kEq1 kBool (kBeq (kMod (y d) kTwo) kZero) kFalse) fun h d =>
        kEqSubst d lvl1 kBool kFalse (kBeq (kMod (y d) kTwo) kZero)
          (kEqSymm lvl1 kBool (kBeq (kMod (y d) kTwo) kZero) kFalse (h d))
          (kRefl1 kInt (ap (kR .intNeg) (kOfNat (kPow (kSucc (x d)) (y d)))))
          (fun b d => kEq1 kInt
            (kBoolIf kInt
              (ap (kR .intNeg) (kOfNat (kPow (kSucc (x d)) (y d))))
              (kOfNat (kPow (kSucc (x d)) (y d))) (b d))
            (ap (kR .intNeg) (kOfNat (kPow (kSucc (x d)) (y d))))))

def chunk7a : List (Declaration .anon) :=
  [intLeBoolDefn, intLeDefn, intNegOfNatDefn, intSubNatNatDefn,
   intSubNatNatGeCertDecl, intSubNatNatLtCertDecl,
   intNegDefn, intAddDefn]

def chunk7b : List (Declaration .anon) :=
  [intSubDefn, intMulDefn, intNatAbsDefn,
   intEdivDefn, intEmodDefn, intPowDefn, intPowEvenCertDecl, intPowOddCertDecl]

def chunk7 : List (Declaration .anon) := chunk7a ++ chunk7b

/-! ## Chunk 8: `Int` decision procedures, `Int.bmod`/`Int.bdiv`, `BitVec.toNat`/`BitVec.ult` -/

def intEqBoolDefn : Declaration .anon :=
  .defnDecl ⟨intEqBoolKey, [], bPiT 0 kInt fun _ d => bPiT d kInt fun _ _ => kBool⟩
    (bLmT 0 kInt fun a d => bLmT d kInt fun b d =>
      kIntRec lvl1 (bLmT d kInt fun _ _ => kBool)
        (bLmT d kNat fun x d =>
          kIntRec lvl1 (bLmT d kInt fun _ _ => kBool)
            (bLmT d kNat fun y d => kBeq (x d) (y d))
            (bLmT d kNat fun _ _ => kFalse) (b d))
        (bLmT d kNat fun x d =>
          kIntRec lvl1 (bLmT d kInt fun _ _ => kBool)
            (bLmT d kNat fun _ _ => kFalse)
            (bLmT d kNat fun y d => kBeq (x d) (y d)) (b d))
        (a d)) .abbrev

def intEqReflDecl : Declaration .anon :=
  .thmDecl ⟨intEqReflKey, [],
    bPiP 0 kInt fun a d => kEq1 kBool (ap2 (kC intEqBoolKey) (a d) (a d)) kTrue⟩
    (bLmP 0 kInt fun a d =>
      kIntRec lvl0 (bLmT d kInt fun a d => kEq1 kBool (ap2 (kC intEqBoolKey) (a d) (a d)) kTrue)
        (bLmP d kNat fun x d => ap (kC natBeqReflKey) (x d))
        (bLmP d kNat fun x d => ap (kC natBeqReflKey) (x d))
        (a d))

def intEqSoundDecl : Declaration .anon :=
  .thmDecl ⟨intEqSoundKey, [],
    bPiP 0 kInt fun a d => bPiP d kInt fun b d =>
      bPiP d (kEq1 kBool (ap2 (kC intEqBoolKey) (a d) (b d)) kTrue) fun _ d =>
        kEq1 kInt (a d) (b d)⟩
    (bLmP 0 kInt fun a d =>
      kIntRec lvl0
        (bLmT d kInt fun a d => bPiP d kInt fun b d =>
          bPiP d (kEq1 kBool (ap2 (kC intEqBoolKey) (a d) (b d)) kTrue) fun _ d =>
            kEq1 kInt (a d) (b d))
        (bLmP d kNat fun x d => bLmP d kInt fun b d =>
          kIntRec lvl0
            (bLmT d kInt fun b d =>
              bPiP d (kEq1 kBool (ap2 (kC intEqBoolKey) (kOfNat (x d)) (b d)) kTrue) fun _ d =>
                kEq1 kInt (kOfNat (x d)) (b d))
            (bLmP d kNat fun y d => bLmP d (kEq1 kBool (kBeq (x d) (y d)) kTrue) fun h d =>
              kEqCongrArg lvl1 lvl1 kNat kInt (kR .intOfNat) (x d) (y d)
                (ap3 (kC natBeqSoundKey) (x d) (y d) (h d)))
            (bLmP d kNat fun y d => bLmP d (kEq1 kBool kFalse kTrue) fun h d =>
              kBoolFT (kEq1 kInt (kOfNat (x d)) (kNegSucc (y d))) (h d))
            (b d))
        (bLmP d kNat fun x d => bLmP d kInt fun b d =>
          kIntRec lvl0
            (bLmT d kInt fun b d =>
              bPiP d (kEq1 kBool (ap2 (kC intEqBoolKey) (kNegSucc (x d)) (b d)) kTrue) fun _ d =>
                kEq1 kInt (kNegSucc (x d)) (b d))
            (bLmP d kNat fun y d => bLmP d (kEq1 kBool kFalse kTrue) fun h d =>
              kBoolFT (kEq1 kInt (kNegSucc (x d)) (kOfNat (y d))) (h d))
            (bLmP d kNat fun y d => bLmP d (kEq1 kBool (kBeq (x d) (y d)) kTrue) fun h d =>
              kEqCongrArg lvl1 lvl1 kNat kInt (kR .intNegSucc) (x d) (y d)
                (ap3 (kC natBeqSoundKey) (x d) (y d) (h d)))
            (b d))
        (a d))

def intDecEqDefn : Declaration .anon :=
  .defnDecl ⟨.role .intDecEq, [], exactRoleTy .intDecEq⟩
    (bLmT 0 kInt fun a d => bLmT d kInt fun b d =>
      kMkDec (kEq1 kInt (a d) (b d)) (ap2 (kC intEqBoolKey) (a d) (b d))
        (ap2 (kC intEqSoundKey) (a d) (b d))
        (completeFromRefl d kInt (kC intEqBoolKey) a b (fun d => ap (kC intEqReflKey) (a d))))
    .abbrev

def intDecEqOOCertDecl : Declaration .anon :=
  .thmDecl ⟨intDecEqOOCertKey, [], exactEqnStmt .intDecEq 0⟩
    (bLmP 0 kNat fun x d => bLmP d kNat fun y d =>
      apN (kC decideMkDecKey)
        [kEq1 kInt (kOfNat (x d)) (kOfNat (y d)),
         ap2 (kC intEqBoolKey) (kOfNat (x d)) (kOfNat (y d)),
         ap2 (kC intEqSoundKey) (kOfNat (x d)) (kOfNat (y d)),
         completeFromRefl d kInt (kC intEqBoolKey)
           (fun d' => kOfNat (x d')) (fun d' => kOfNat (y d'))
           (fun d' => ap (kC intEqReflKey) (kOfNat (x d')))])

def intDecEqNNCertDecl : Declaration .anon :=
  .thmDecl ⟨intDecEqNNCertKey, [], exactEqnStmt .intDecEq 3⟩
    (bLmP 0 kNat fun x d => bLmP d kNat fun y d =>
      apN (kC decideMkDecKey)
        [kEq1 kInt (kNegSucc (x d)) (kNegSucc (y d)),
         ap2 (kC intEqBoolKey) (kNegSucc (x d)) (kNegSucc (y d)),
         ap2 (kC intEqSoundKey) (kNegSucc (x d)) (kNegSucc (y d)),
         completeFromRefl d kInt (kC intEqBoolKey)
           (fun d' => kNegSucc (x d')) (fun d' => kNegSucc (y d'))
           (fun d' => ap (kC intEqReflKey) (kNegSucc (x d')))])

def intDecLeDefn : Declaration .anon :=
  .defnDecl ⟨.role .intDecLe, [], exactRoleTy .intDecLe⟩
    (bLmT 0 kInt fun a d => bLmT d kInt fun b d =>
      kMkDec (ap2 (kR .intLe) (a d) (b d)) (ap2 (kC intLeBoolKey) (a d) (b d))
        (bLmP d (kEq1 kBool (ap2 (kC intLeBoolKey) (a d) (b d)) kTrue) fun h d => h d)
        (eqTrueComplete d (fun d => ap2 (kC intLeBoolKey) (a d) (b d))))
    .abbrev

def intDecLeOOCertDecl : Declaration .anon :=
  .thmDecl ⟨intDecLeOOCertKey, [], exactEqnStmt .intDecLe 0⟩
    (bLmP 0 kNat fun x d => bLmP d kNat fun y d =>
      apN (kC decideMkDecKey)
        [ap2 (kR .intLe) (kOfNat (x d)) (kOfNat (y d)),
         ap2 (kC intLeBoolKey) (kOfNat (x d)) (kOfNat (y d)),
         bLmP d (kEq1 kBool (ap2 (kC intLeBoolKey) (kOfNat (x d)) (kOfNat (y d))) kTrue) fun h d => h d,
         eqTrueComplete d (fun d => ap2 (kC intLeBoolKey) (kOfNat (x d)) (kOfNat (y d)))])

def intDecLeNNCertDecl : Declaration .anon :=
  .thmDecl ⟨intDecLeNNCertKey, [], exactEqnStmt .intDecLe 3⟩
    (bLmP 0 kNat fun x d => bLmP d kNat fun y d =>
      apN (kC decideMkDecKey)
        [ap2 (kR .intLe) (kNegSucc (x d)) (kNegSucc (y d)),
         ap2 (kC intLeBoolKey) (kNegSucc (x d)) (kNegSucc (y d)),
         bLmP d (kEq1 kBool (ap2 (kC intLeBoolKey) (kNegSucc (x d)) (kNegSucc (y d))) kTrue) fun h d => h d,
         eqTrueComplete d (fun d => ap2 (kC intLeBoolKey) (kNegSucc (x d)) (kNegSucc (y d)))])

def intDecLtDefn : Declaration .anon :=
  .defnDecl ⟨.role .intDecLt, [], exactRoleTy .intDecLt⟩
    (bLmT 0 kInt fun a d => bLmT d kInt fun b d =>
      ap2 (kR .intDecLe) (ap2 (kR .intAdd) (a d) (kOfNat kOne)) (b d)) .abbrev

def intBmodDefn : Declaration .anon :=
  .defnDecl ⟨.role .intBmod, [], exactRoleTy .intBmod⟩
    (bLmT 0 kInt fun x d => bLmT d kNat fun m d =>
      let r := ap2 (kR .intEmod) (x d) (kOfNat (m d))
      bmodIte (x d) (m d) r (ap2 (kR .intSub) r (kOfNat (m d)))) .abbrev

def intBdivDefn : Declaration .anon :=
  .defnDecl ⟨.role .intBdiv, [], exactRoleTy .intBdiv⟩
    (bLmT 0 kInt fun x d => bLmT d kNat fun m d =>
      let q := ap2 (kR .intEdiv) (x d) (kOfNat (m d))
      apN (kR .ifThenElse [lvl1])
        [kInt, kEq1 kNat (m d) kZero, ap2 (kR .natDecEq) (m d) kZero, kOfNat kZero,
         bmodIte (x d) (m d) q (ap2 (kR .intAdd) q (kOfNat kOne))]) .abbrev

def bitVecToNatDefn : Declaration .anon :=
  .defnDecl ⟨.role .bitVecToNat, [], exactRoleTy .bitVecToNat⟩
    (bLmT 0 kNat fun w d => bLmT d (ap (kR .bitVec) (w d)) fun x d => x d) .abbrev

def bitVecUltDefn : Declaration .anon :=
  .defnDecl ⟨.role .bitVecUlt, [], exactRoleTy .bitVecUlt⟩
    (bLmT 0 kNat fun w d => bLmT d (ap (kR .bitVec) (w d)) fun x d =>
      bLmT d (ap (kR .bitVec) (w d)) fun y d => kBle (kSucc (x d)) (y d)) .abbrev

def chunk8a : List (Declaration .anon) :=
  [intEqBoolDefn, intEqReflDecl, intEqSoundDecl,
   intDecEqDefn, intDecEqOOCertDecl, intDecEqNNCertDecl,
   intDecLeDefn]

def chunk8b : List (Declaration .anon) :=
  [intDecLeOOCertDecl, intDecLeNNCertDecl,
   intDecLtDefn, intBmodDefn, intBdivDefn, bitVecToNatDefn, bitVecUltDefn]

def chunk8 : List (Declaration .anon) := chunk8a ++ chunk8b

/-! ## Chunk 9: `List.append`, `Char.utf8Size`, and `String` operations & certificates -/

def listNatBeqDefn : Declaration .anon :=
  .defnDecl ⟨listNatBeqKey, [], bPiT 0 (kList lvl0 kChar) fun _ d =>
    bPiT d (kList lvl0 kChar) fun _ _ => kBool⟩
    (bLmT 0 (kList lvl0 kChar) fun xs d =>
      kListRec lvl1 lvl0 kChar (bLmT d (kList lvl0 kChar) fun _ d =>
          bPiT d (kList lvl0 kChar) fun _ _ => kBool)
        (bLmT d (kList lvl0 kChar) fun ys d =>
          kListRec lvl1 lvl0 kChar (bLmT d (kList lvl0 kChar) fun _ _ => kBool) kTrue
            (bLmT d kChar fun _ d => bLmT d (kList lvl0 kChar) fun _ d =>
              bLmT d kBool fun _ _ => kFalse) (ys d))
        (bLmT d kChar fun h1 d => bLmT d (kList lvl0 kChar) fun _ d =>
          bLmT d (bPiT d (kList lvl0 kChar) fun _ _ => kBool) fun ih d =>
            bLmT d (kList lvl0 kChar) fun ys d =>
              kListRec lvl1 lvl0 kChar (bLmT d (kList lvl0 kChar) fun _ _ => kBool) kFalse
                (bLmT d kChar fun h2 d => bLmT d (kList lvl0 kChar) fun t2 d =>
                  bLmT d kBool fun _ d => kBoolIf kBool kFalse (ap (ih d) (t2 d)) (kBeq (h1 d) (h2 d)))
                (ys d))
        (xs d)) .abbrev

def listNatBeqReflDecl : Declaration .anon :=
  .thmDecl ⟨listNatBeqReflKey, [],
    bPiP 0 (kList lvl0 kChar) fun xs d =>
      kEq1 kBool (ap2 (kC listNatBeqKey) (xs d) (xs d)) kTrue⟩
    (bLmP 0 (kList lvl0 kChar) fun xs d =>
      kListRec lvl0 lvl0 kChar
        (bLmT d (kList lvl0 kChar) fun xs d =>
          kEq1 kBool (ap2 (kC listNatBeqKey) (xs d) (xs d)) kTrue)
        (kRefl1 kBool kTrue)
        (bLmP d kChar fun h d => bLmP d (kList lvl0 kChar) fun t d =>
          bLmP d (kEq1 kBool (ap2 (kC listNatBeqKey) (t d) (t d)) kTrue) fun ih d =>
            kEqSubst d lvl1 kBool kTrue (kBeq (h d) (h d))
              (kEqSymm lvl1 kBool (kBeq (h d) (h d)) kTrue (ap (kC natBeqReflKey) (h d)))
              (ih d)
              (fun b d => kEq1 kBool (kBoolIf kBool kFalse (ap2 (kC listNatBeqKey) (t d) (t d)) (b d)) kTrue))
        (xs d))

def listNatBeqSoundDecl : Declaration .anon :=
  .thmDecl ⟨listNatBeqSoundKey, [],
    bPiP 0 (kList lvl0 kChar) fun xs d => bPiP d (kList lvl0 kChar) fun ys d =>
      bPiP d (kEq1 kBool (ap2 (kC listNatBeqKey) (xs d) (ys d)) kTrue) fun _ d =>
        kEq1 (kList lvl0 kChar) (xs d) (ys d)⟩
    (bLmP 0 (kList lvl0 kChar) fun xs d =>
      kListRec lvl0 lvl0 kChar
        (bLmT d (kList lvl0 kChar) fun xs d => bPiP d (kList lvl0 kChar) fun ys d =>
          bPiP d (kEq1 kBool (ap2 (kC listNatBeqKey) (xs d) (ys d)) kTrue) fun _ d =>
            kEq1 (kList lvl0 kChar) (xs d) (ys d))
        (bLmP d (kList lvl0 kChar) fun ys d =>
          kListRec lvl0 lvl0 kChar
            (bLmT d (kList lvl0 kChar) fun ys d =>
              bPiP d (kEq1 kBool (ap2 (kC listNatBeqKey) (kNil lvl0 kChar) (ys d)) kTrue) fun _ d =>
                kEq1 (kList lvl0 kChar) (kNil lvl0 kChar) (ys d))
            (bLmP d (kEq1 kBool kTrue kTrue) fun _ _ => kRefl1 (kList lvl0 kChar) (kNil lvl0 kChar))
            (bLmP d kChar fun h2 d => bLmP d (kList lvl0 kChar) fun t2 d =>
              bLmP d (bPiP d (kEq1 kBool (ap2 (kC listNatBeqKey) (kNil lvl0 kChar) (t2 d)) kTrue) fun _ d =>
                kEq1 (kList lvl0 kChar) (kNil lvl0 kChar) (t2 d)) fun _ d =>
                bLmP d (kEq1 kBool kFalse kTrue) fun h d =>
                  kBoolFT (kEq1 (kList lvl0 kChar) (kNil lvl0 kChar) (kCons lvl0 kChar (h2 d) (t2 d))) (h d))
            (ys d))
        (bLmP d kChar fun h1 d => bLmP d (kList lvl0 kChar) fun t1 d =>
          bLmP d (bPiP d (kList lvl0 kChar) fun ys d =>
            bPiP d (kEq1 kBool (ap2 (kC listNatBeqKey) (t1 d) (ys d)) kTrue) fun _ d =>
              kEq1 (kList lvl0 kChar) (t1 d) (ys d)) fun ih d =>
            bLmP d (kList lvl0 kChar) fun ys d =>
              kListRec lvl0 lvl0 kChar
                (bLmT d (kList lvl0 kChar) fun ys d =>
                  bPiP d (kEq1 kBool (ap2 (kC listNatBeqKey) (kCons lvl0 kChar (h1 d) (t1 d)) (ys d)) kTrue) fun _ d =>
                    kEq1 (kList lvl0 kChar) (kCons lvl0 kChar (h1 d) (t1 d)) (ys d))
                (bLmP d (kEq1 kBool kFalse kTrue) fun h d =>
                  kBoolFT (kEq1 (kList lvl0 kChar) (kCons lvl0 kChar (h1 d) (t1 d)) (kNil lvl0 kChar)) (h d))
                (bLmP d kChar fun h2 d => bLmP d (kList lvl0 kChar) fun t2 d =>
                  bLmP d (bPiP d (kEq1 kBool (ap2 (kC listNatBeqKey) (kCons lvl0 kChar (h1 d) (t1 d)) (t2 d)) kTrue) fun _ d =>
                    kEq1 (kList lvl0 kChar) (kCons lvl0 kChar (h1 d) (t1 d)) (t2 d)) fun _ d =>
                    bLmP d (kEq1 kBool (kBoolIf kBool kFalse (ap2 (kC listNatBeqKey) (t1 d) (t2 d))
                      (kBeq (h1 d) (h2 d))) kTrue) fun h d =>
                      ap
                        (kBoolRec lvl0
                          (bLmT d kBool fun b d =>
                            bPiP d (kEq1 kBool (kBeq (h1 d) (h2 d)) (b d)) fun _ d =>
                              bPiP d (kEq1 kBool (kBoolIf kBool kFalse (ap2 (kC listNatBeqKey) (t1 d) (t2 d)) (b d)) kTrue) fun _ d =>
                                kEq1 (kList lvl0 kChar) (kCons lvl0 kChar (h1 d) (t1 d))
                                  (kCons lvl0 kChar (h2 d) (t2 d)))
                          (bLmP d (kEq1 kBool (kBeq (h1 d) (h2 d)) kFalse) fun _ d =>
                            bLmP d (kEq1 kBool kFalse kTrue) fun hf d =>
                              kBoolFT (kEq1 (kList lvl0 kChar) (kCons lvl0 kChar (h1 d) (t1 d))
                                (kCons lvl0 kChar (h2 d) (t2 d))) (hf d))
                          (bLmP d (kEq1 kBool (kBeq (h1 d) (h2 d)) kTrue) fun hb d =>
                            bLmP d (kEq1 kBool (ap2 (kC listNatBeqKey) (t1 d) (t2 d)) kTrue) fun ht d =>
                              kEqTrans lvl1 (kList lvl0 kChar)
                                (kCons lvl0 kChar (h1 d) (t1 d))
                                (kCons lvl0 kChar (h2 d) (t1 d))
                                (kCons lvl0 kChar (h2 d) (t2 d))
                                (kEqCongrArg lvl1 lvl1 kChar (kList lvl0 kChar)
                                  (bLmT d kChar fun c d => kCons lvl0 kChar (c d) (t1 d))
                                  (h1 d) (h2 d) (ap3 (kC natBeqSoundKey) (h1 d) (h2 d) (hb d)))
                                (kEqCongrArg lvl1 lvl1 (kList lvl0 kChar) (kList lvl0 kChar)
                                  (bLmT d (kList lvl0 kChar) fun tl d => kCons lvl0 kChar (h2 d) (tl d))
                                  (t1 d) (t2 d) (ap2 (ih d) (t2 d) (ht d))))
                          (kBeq (h1 d) (h2 d)))
                        (kRefl1 kBool (kBeq (h1 d) (h2 d)))
                      |> fun e => ap e (h d))
                (ys d))
        (xs d))

def stringDecEqDefn : Declaration .anon :=
  .defnDecl ⟨.role .stringDecEq, [], exactRoleTy .stringDecEq⟩
    (bLmT 0 kStr fun a d => bLmT d kStr fun b d =>
      kMkDec (kEq1 kStr (a d) (b d)) (ap2 (kC listNatBeqKey) (a d) (b d))
        (ap2 (kC listNatBeqSoundKey) (a d) (b d))
        (completeFromRefl d kStr (kC listNatBeqKey) a b (fun d => ap (kC listNatBeqReflKey) (a d))))
    .abbrev

def stringDecEqCertDecl : Declaration .anon :=
  .thmDecl ⟨stringDecEqCertKey, [], exactEqnStmt .stringDecEq 0⟩
    (bLmP 0 kStr fun s d =>
      kEqTrans lvl1 kBool
        (kDecide (kEq1 kStr (s d) (s d)) (ap2 (kR .stringDecEq) (s d) (s d)))
        (ap2 (kC listNatBeqKey) (s d) (s d))
        kTrue
        (apN (kC decideMkDecKey)
          [kEq1 kStr (s d) (s d), ap2 (kC listNatBeqKey) (s d) (s d),
           ap2 (kC listNatBeqSoundKey) (s d) (s d),
           completeFromRefl d kStr (kC listNatBeqKey) s s (fun d => ap (kC listNatBeqReflKey) (s d))])
        (ap (kC listNatBeqReflKey) (s d)))

def stringToByteArrayDefn : Declaration .anon :=
  .defnDecl ⟨.role .stringToByteArray, [], exactRoleTy .stringToByteArray⟩
    (bLmT 0 kStr fun _ _ => kR .byteArrayEmpty) .abbrev

def listAppendDefn : Declaration .anon :=
  .defnDecl ⟨.role .listAppend, [0], exactRoleTy .listAppend⟩
    (bLmT 0 (.sort (.succ lvlU0)) fun α d =>
      bLmT d (kList lvlU0 (α d)) fun xs d => bLmT d (kList lvlU0 (α d)) fun ys d =>
        kListRec (.succ lvlU0) lvlU0 (α d)
          (bLmT d (kList lvlU0 (α d)) fun _ d => kList lvlU0 (α d))
          (ys d)
          (bLmT d (α d) fun hd d => bLmT d (kList lvlU0 (α d)) fun _ d =>
            bLmT d (kList lvlU0 (α d)) fun ih d => kCons lvlU0 (α d) (hd d) (ih d))
          (xs d)) .abbrev

def stringAppendDefn : Declaration .anon :=
  .defnDecl ⟨.role .stringAppend, [], exactRoleTy .stringAppend⟩
    (bLmT 0 kStr fun xs d => bLmT d kStr fun ys d =>
      ap3 (kR .listAppend [lvl0]) kChar (xs d) (ys d)) .abbrev

def bleTransThmDecl : Declaration .anon :=
  .thmDecl ⟨bleTransKey, [], bleTransTy⟩ bleTransProof

def bleSuccFalseThmDecl : Declaration .anon :=
  .thmDecl ⟨bleSuccFalseKey, [], bleSuccFalseTy⟩ bleSuccFalseProof

def charUtf8SizeDefn : Declaration .anon :=
  .defnDecl ⟨.role .charUtf8Size, [], exactRoleTy .charUtf8Size⟩
    (bLmT 0 kChar fun n d =>
      kBoolIf kNat
        (kBoolIf kNat
          (kBoolIf kNat (specNum 4) (specNum 3) (kBle (kSucc (n d)) (specNum 0x10000)))
          (specNum 2) (kBle (kSucc (n d)) (specNum 0x800)))
        (specNum 1) (kBle (kSucc (n d)) (specNum 0x80))) .abbrev

def charUtf8Size1CertDecl : Declaration .anon :=
  .thmDecl ⟨charUtf8Size1CertKey, [], exactEqnStmt .charUtf8Size 0⟩
    (bLmP 0 kNat fun n d =>
      bLmP d (kEq1 kBool (kBle (kSucc (n d)) (specNum 0x80)) kTrue) fun h1 d =>
        kEqSubst d lvl1 kBool kTrue (kBle (kSucc (n d)) (specNum 0x80))
          (kEqSymm lvl1 kBool (kBle (kSucc (n d)) (specNum 0x80)) kTrue (h1 d))
          (kRefl1 kNat (specNum 1))
          (fun b d => kEq1 kNat
            (kBoolIf kNat
              (kBoolIf kNat
                (kBoolIf kNat (specNum 4) (specNum 3) (kBle (kSucc (n d)) (specNum 0x10000)))
                (specNum 2) (kBle (kSucc (n d)) (specNum 0x800)))
              (specNum 1) (b d))
            (specNum 1)))

def charUtf8Size2CertDecl : Declaration .anon :=
  .thmDecl ⟨charUtf8Size2CertKey, [], exactEqnStmt .charUtf8Size 1⟩
    (bLmP 0 kNat fun n d =>
      bLmP d (kEq1 kBool (kBle (specNum 0x80) (n d)) kTrue) fun h1 d =>
        bLmP d (kEq1 kBool (kBle (kSucc (n d)) (specNum 0x800)) kTrue) fun h2 d =>
          let hf1 := ap3 (kC bleSuccFalseKey) (specNum 0x80) (n d) (h1 d)
          kEqSubst d lvl1 kBool kFalse (kBle (kSucc (n d)) (specNum 0x80))
            (kEqSymm lvl1 kBool (kBle (kSucc (n d)) (specNum 0x80)) kFalse hf1)
            (kEqSubst d lvl1 kBool kTrue (kBle (kSucc (n d)) (specNum 0x800))
              (kEqSymm lvl1 kBool (kBle (kSucc (n d)) (specNum 0x800)) kTrue (h2 d))
              (kRefl1 kNat (specNum 2))
              (fun b d => kEq1 kNat
                (kBoolIf kNat
                  (kBoolIf kNat (specNum 4) (specNum 3) (kBle (kSucc (n d)) (specNum 0x10000)))
                  (specNum 2) (b d))
                (specNum 2)))
            (fun b d => kEq1 kNat
              (kBoolIf kNat
                (kBoolIf kNat
                  (kBoolIf kNat (specNum 4) (specNum 3) (kBle (kSucc (n d)) (specNum 0x10000)))
                  (specNum 2) (kBle (kSucc (n d)) (specNum 0x800)))
                (specNum 1) (b d))
              (specNum 2)))

def charUtf8Size3CertDecl : Declaration .anon :=
  .thmDecl ⟨charUtf8Size3CertKey, [], exactEqnStmt .charUtf8Size 2⟩
    (bLmP 0 kNat fun n d =>
      bLmP d (kEq1 kBool (kBle (specNum 0x800) (n d)) kTrue) fun h1 d =>
        bLmP d (kEq1 kBool (kBle (kSucc (n d)) (specNum 0xD800)) kTrue) fun h2 d =>
          let hge80 := apN (kC bleTransKey) [specNum 0x80, specNum 0x800, n d, kRefl1 kBool kTrue, h1 d]
          let hf1 := ap3 (kC bleSuccFalseKey) (specNum 0x80) (n d) hge80
          let hf2 := ap3 (kC bleSuccFalseKey) (specNum 0x800) (n d) (h1 d)
          let ht3 := apN (kC bleTransKey) [kSucc (n d), specNum 0xD800, specNum 0x10000, h2 d, kRefl1 kBool kTrue]
          kEqSubst d lvl1 kBool kFalse (kBle (kSucc (n d)) (specNum 0x80))
            (kEqSymm lvl1 kBool (kBle (kSucc (n d)) (specNum 0x80)) kFalse hf1)
            (kEqSubst d lvl1 kBool kFalse (kBle (kSucc (n d)) (specNum 0x800))
              (kEqSymm lvl1 kBool (kBle (kSucc (n d)) (specNum 0x800)) kFalse hf2)
              (kEqSubst d lvl1 kBool kTrue (kBle (kSucc (n d)) (specNum 0x10000))
                (kEqSymm lvl1 kBool (kBle (kSucc (n d)) (specNum 0x10000)) kTrue ht3)
                (kRefl1 kNat (specNum 3))
                (fun b d => kEq1 kNat (kBoolIf kNat (specNum 4) (specNum 3) (b d)) (specNum 3)))
              (fun b d => kEq1 kNat
                (kBoolIf kNat
                  (kBoolIf kNat (specNum 4) (specNum 3) (kBle (kSucc (n d)) (specNum 0x10000)))
                  (specNum 2) (b d))
                (specNum 3)))
            (fun b d => kEq1 kNat
              (kBoolIf kNat
                (kBoolIf kNat
                  (kBoolIf kNat (specNum 4) (specNum 3) (kBle (kSucc (n d)) (specNum 0x10000)))
                  (specNum 2) (kBle (kSucc (n d)) (specNum 0x800)))
                (specNum 1) (b d))
              (specNum 3)))

def charUtf8Size4CertDecl : Declaration .anon :=
  .thmDecl ⟨charUtf8Size4CertKey, [], exactEqnStmt .charUtf8Size 3⟩
    (bLmP 0 kNat fun n d =>
      bLmP d (kEq1 kBool (kBle (specNum 0xE000) (n d)) kTrue) fun h1 d =>
        bLmP d (kEq1 kBool (kBle (kSucc (n d)) (specNum 0x10000)) kTrue) fun h2 d =>
          let hge80 := apN (kC bleTransKey) [specNum 0x80, specNum 0xE000, n d, kRefl1 kBool kTrue, h1 d]
          let hge800 := apN (kC bleTransKey) [specNum 0x800, specNum 0xE000, n d, kRefl1 kBool kTrue, h1 d]
          let hf1 := ap3 (kC bleSuccFalseKey) (specNum 0x80) (n d) hge80
          let hf2 := ap3 (kC bleSuccFalseKey) (specNum 0x800) (n d) hge800
          kEqSubst d lvl1 kBool kFalse (kBle (kSucc (n d)) (specNum 0x80))
            (kEqSymm lvl1 kBool (kBle (kSucc (n d)) (specNum 0x80)) kFalse hf1)
            (kEqSubst d lvl1 kBool kFalse (kBle (kSucc (n d)) (specNum 0x800))
              (kEqSymm lvl1 kBool (kBle (kSucc (n d)) (specNum 0x800)) kFalse hf2)
              (kEqSubst d lvl1 kBool kTrue (kBle (kSucc (n d)) (specNum 0x10000))
                (kEqSymm lvl1 kBool (kBle (kSucc (n d)) (specNum 0x10000)) kTrue (h2 d))
                (kRefl1 kNat (specNum 3))
                (fun b d => kEq1 kNat (kBoolIf kNat (specNum 4) (specNum 3) (b d)) (specNum 3)))
              (fun b d => kEq1 kNat
                (kBoolIf kNat
                  (kBoolIf kNat (specNum 4) (specNum 3) (kBle (kSucc (n d)) (specNum 0x10000)))
                  (specNum 2) (b d))
                (specNum 3)))
            (fun b d => kEq1 kNat
              (kBoolIf kNat
                (kBoolIf kNat
                  (kBoolIf kNat (specNum 4) (specNum 3) (kBle (kSucc (n d)) (specNum 0x10000)))
                  (specNum 2) (kBle (kSucc (n d)) (specNum 0x800)))
                (specNum 1) (b d))
              (specNum 3)))

def charUtf8Size5CertDecl : Declaration .anon :=
  .thmDecl ⟨charUtf8Size5CertKey, [], exactEqnStmt .charUtf8Size 4⟩
    (bLmP 0 kNat fun n d =>
      bLmP d (kEq1 kBool (kBle (specNum 0x10000) (n d)) kTrue) fun h1 d =>
        bLmP d (kEq1 kBool (kBle (kSucc (n d)) (specNum 0x110000)) kTrue) fun _ d =>
          let hge80 := apN (kC bleTransKey) [specNum 0x80, specNum 0x10000, n d, kRefl1 kBool kTrue, h1 d]
          let hge800 := apN (kC bleTransKey) [specNum 0x800, specNum 0x10000, n d, kRefl1 kBool kTrue, h1 d]
          let hf1 := ap3 (kC bleSuccFalseKey) (specNum 0x80) (n d) hge80
          let hf2 := ap3 (kC bleSuccFalseKey) (specNum 0x800) (n d) hge800
          let hf3 := ap3 (kC bleSuccFalseKey) (specNum 0x10000) (n d) (h1 d)
          kEqSubst d lvl1 kBool kFalse (kBle (kSucc (n d)) (specNum 0x80))
            (kEqSymm lvl1 kBool (kBle (kSucc (n d)) (specNum 0x80)) kFalse hf1)
            (kEqSubst d lvl1 kBool kFalse (kBle (kSucc (n d)) (specNum 0x800))
              (kEqSymm lvl1 kBool (kBle (kSucc (n d)) (specNum 0x800)) kFalse hf2)
              (kEqSubst d lvl1 kBool kFalse (kBle (kSucc (n d)) (specNum 0x10000))
                (kEqSymm lvl1 kBool (kBle (kSucc (n d)) (specNum 0x10000)) kFalse hf3)
                (kRefl1 kNat (specNum 4))
                (fun b d => kEq1 kNat (kBoolIf kNat (specNum 4) (specNum 3) (b d)) (specNum 4)))
              (fun b d => kEq1 kNat
                (kBoolIf kNat
                  (kBoolIf kNat (specNum 4) (specNum 3) (kBle (kSucc (n d)) (specNum 0x10000)))
                  (specNum 2) (b d))
                (specNum 4)))
            (fun b d => kEq1 kNat
              (kBoolIf kNat
                (kBoolIf kNat
                  (kBoolIf kNat (specNum 4) (specNum 3) (kBle (kSucc (n d)) (specNum 0x10000)))
                  (specNum 2) (kBle (kSucc (n d)) (specNum 0x800)))
                (specNum 1) (b d))
              (specNum 4)))

def stringUtf8ByteSizeDefn : Declaration .anon :=
  .defnDecl ⟨.role .stringUtf8ByteSize, [], exactRoleTy .stringUtf8ByteSize⟩
    (bLmT 0 kStr fun s d =>
      kListRec lvl1 lvl0 kChar (bLmT d (kList lvl0 kChar) fun _ _ => kNat) kZero
        (bLmT d kChar fun c d => bLmT d (kList lvl0 kChar) fun _ d =>
          bLmT d kNat fun ih d => kAdd (ap (kR .charUtf8Size) (c d)) (ih d))
        (s d)) .abbrev

def stringBackDefn : Declaration .anon :=
  .defnDecl ⟨.role .stringBack, [], exactRoleTy .stringBack⟩
    (bLmT 0 kStr fun s d =>
      kListRec lvl1 lvl0 kChar (bLmT d (kList lvl0 kChar) fun _ _ => kChar)
        (ap (kC charOfNatName) (specNum 65))
        (bLmT d kChar fun c d => bLmT d (kList lvl0 kChar) fun cs d =>
          bLmT d kChar fun ih d =>
            kListRec lvl1 lvl0 kChar (bLmT d (kList lvl0 kChar) fun _ _ => kChar) (c d)
              (bLmT d kChar fun _ d => bLmT d (kList lvl0 kChar) fun _ d =>
                bLmT d kChar fun _ d => ih d)
              (cs d))
        (s d)) .abbrev

def chunk9a1 : List (Declaration .anon) :=
  [listNatBeqDefn, listNatBeqReflDecl, listNatBeqSoundDecl,
   stringDecEqDefn]

def chunk9a2 : List (Declaration .anon) :=
  [stringDecEqCertDecl, stringToByteArrayDefn,
   listAppendDefn, stringAppendDefn]

def chunk9a : List (Declaration .anon) := chunk9a1 ++ chunk9a2

def chunk9b1 : List (Declaration .anon) :=
  [bleTransThmDecl, bleSuccFalseThmDecl,
   charUtf8SizeDefn, charUtf8Size1CertDecl, charUtf8Size2CertDecl]

def chunk9b2a : List (Declaration .anon) :=
  [charUtf8Size3CertDecl, charUtf8Size4CertDecl]

def chunk9b2b : List (Declaration .anon) :=
  [charUtf8Size5CertDecl, stringUtf8ByteSizeDefn, stringBackDefn]

def chunk9b2 : List (Declaration .anon) := chunk9b2a ++ chunk9b2b

/-- The complete synthetic 108-role declaration stream (left-associated concatenation of 17 chunks). -/
def synthDecls : List (Declaration .anon) :=
  chunk1a ++ chunk1b ++ chunk2 ++ chunk3a ++ chunk3b ++ chunk4a ++ chunk4b ++
  chunk5a ++ chunk5b ++ chunk5c ++ chunk6a ++ chunk6b ++ chunk7 ++ chunk8 ++
  chunk9a ++ chunk9b1 ++ chunk9b2

/-- Fuel sufficient to check every declaration and closed equation. -/
def synthFuel : Nat := 256

/-- Purely install a pinned basis block into `env`. -/
def pushBasisEnv (env : Env .anon) (kind : BasisKind) : Env .anon :=
  kind.declsA.foldl (fun e ci => ⟨ci :: e.consts⟩) env

/-- Purely install a pre-annotated non-inductive declaration into `env`. -/
def pushDeclEnv (env : Env .anon) : Declaration .anon → Env .anon
  | .defnDecl cv v h => ⟨.defnInfo cv v h :: env.consts⟩
  | .thmDecl cv v => ⟨.thmInfo cv v :: env.consts⟩
  | .axiomDecl cv =>
    if Ix.Kernel.keyEqFO cv.name propextName || Ix.Kernel.keyEqFO cv.name choiceName then
      ⟨.axiomInfo cv :: env.consts⟩
    else env
  | .opaqueDecl _ _ => env
  | .basisDecl kind => pushBasisEnv env kind
  | _ => env

/-- Explicit post-chunk environments (`env1a .. env9a, synthEnv`) constructed directly
without re-evaluating earlier checker chunks. -/
def env1a : Env .anon :=
  let e := ([.eqK, .natK, .punitK, .emptyK, .falseK, .quotK] : List BasisKind).foldl
    pushBasisEnv Env.empty
  let e := boolSpec.installInto e
  let e := pushDeclEnv (pushDeclEnv e trueDefn) trueIntroDefn
  let e := nonemptySpec.installInto (iffSpec.installInto (andSpec.installInto e))
  pushDeclEnv (pushDeclEnv e (.axiomDecl propextA)) (.axiomDecl choiceA)

def env1b : Env .anon :=
  let e := pushDeclEnv env1a notDefn
  let e := listSpec.installInto (intSpec.installInto (decidableSpec.installInto e))
  [charDefn, charOfNatDefn, stringDefn, stringOfListDefn,
   byteArrayDefn, byteArrayEmptyDefn, bitVecDefn].foldl pushDeclEnv e

def env2 : Env .anon := chunk2.foldl pushDeclEnv env1b
def env3a : Env .anon := chunk3a.foldl pushDeclEnv env2
def env3b : Env .anon := chunk3b.foldl pushDeclEnv env3a
def env4a : Env .anon := chunk4a.foldl pushDeclEnv env3b
def env4b : Env .anon := chunk4b.foldl pushDeclEnv env4a
def env5a : Env .anon := chunk5a.foldl pushDeclEnv env4b
def env5b : Env .anon := chunk5b.foldl pushDeclEnv env5a
def env5c : Env .anon := chunk5c.foldl pushDeclEnv env5b
def env6a : Env .anon := chunk6a.foldl pushDeclEnv env5c
def env6b : Env .anon := chunk6b.foldl pushDeclEnv env6a
def env7a : Env .anon := chunk7a.foldl pushDeclEnv env6b
def env7 : Env .anon := chunk7b.foldl pushDeclEnv env7a
def env8a : Env .anon := chunk8a.foldl pushDeclEnv env7
def env8 : Env .anon := chunk8b.foldl pushDeclEnv env8a
def env9a1 : Env .anon := chunk9a1.foldl pushDeclEnv env8
def env9a : Env .anon := chunk9a2.foldl pushDeclEnv env9a1
def env9b1 : Env .anon := chunk9b1.foldl pushDeclEnv env9a
def env9b2a : Env .anon := chunk9b2a.foldl pushDeclEnv env9b1

/-- The kernel-checked synthetic 108-role environment. -/
def synthEnv : Env .anon := chunk9b2b.foldl pushDeclEnv env9b2a

/-- Persistent `KeyTrie` index of `synthEnv` (`EnvAgree synthTrie 0 synthEnv`). -/
def synthTrie : Ix.Kernel.FinalTrie .anon := Ix.Kernel.mkTrieOfEnv synthEnv

/-! ## Certificate map for `.eqns` roles and the 108-role `RoleTable` -/

/-- Per-equation witness map for `.eqns` roles: `none` = definitional equality,
`some k` = stored certificate theorem `k` in `synthEnv`. -/
def eqnsCertsOf : Role → List (Option KKey)
  | .decidableDecide => [none, none, some decideExtCertKey]
  | .natDecEq => [some natDecEqCertKey]
  | .natDecLe => [some natDecLeCertKey]
  | .intSubNatNat => [some intSubNatNatGeCertKey, some intSubNatNatLtCertKey]
  | .intPow => [none, some intPowEvenCertKey, some intPowOddCertKey]
  | .stringDecEq => [some stringDecEqCertKey]
  | .intDecEq => [some intDecEqOOCertKey, none, none, some intDecEqNNCertKey]
  | .intDecLe => [some intDecLeOOCertKey, none, none, some intDecLeNNCertKey]
  | .charUtf8Size =>
    [some charUtf8Size1CertKey, some charUtf8Size2CertKey, some charUtf8Size3CertKey,
     some charUtf8Size4CertKey, some charUtf8Size5CertKey]
  | r => (eqnsOfRole r).map fun _ => none

/-- Extract the underlying 32-byte address of a helper key. -/
def helperKeyAddr : KKey → Address
  | .id a => a
  | _ => synthAddr 0xFF 0xFF

/-- Build the `RoleTable` evidence array for role `r`. -/
def synthRoleTableEvidenceFor (r : Role) : Option (Role × Array (Evidence Address)) :=
  match r.spec (md := .anon) with
  | .ops _ eqs =>
    some (r, (eqs.zipIdx.map fun (e, i) =>
      if e.1.isEmpty then .defeq else .proof (synthAddr 0x41 (r.idx.toUInt8 * 4 + i.toUInt8))).toArray)
  | .eqns _ _ _ =>
    some (r, ((eqnsCertsOf r).map fun
      | none => .defeq
      | some k => .proof (helperKeyAddr k)).toArray)
  | _ => none

/-- The canonical synthetic 108-role `RoleTable`. -/
def synthRoleTable : RoleTable where
  version := Ix.Kernel.specVersion
  bound := (Role.all.map fun r => (r, synthAddr 0x01 r.idx.toUInt8)).toArray
  evidence := (Role.all.filterMap synthRoleTableEvidenceFor).toArray

/-! ## Proofs and certified witness assembly -/

universe w

/-! ### 1. Canonical 108-role `RoleTable` certification -/

theorem synthRoleTable_bound_size : synthRoleTable.bound.size = 108 := by
  decide

set_option maxRecDepth 100000 in
theorem synthRoleTable_allBound : ∀ r : Role, (synthRoleTable.addressOf? r).isSome = true := by
  intro r
  cases r <;> decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem synthRoleTable_wireWF : synthRoleTable.wireWF = true := by
  decide

theorem synthRoleTable_roundtrip :
    RoleTable.ofBytes synthRoleTable.toBytes = some synthRoleTable :=
  RoleTable.ofBytes_toBytes synthRoleTable synthRoleTable_wireWF

private def isOkUnit {ε : Type} : Except ε Unit → Bool
  | .ok () => true
  | .error _ => false

private theorem eq_ok_unit_of_isOkUnit {ε : Type} {r : Except ε Unit}
    (h : isOkUnit r = true) : r = .ok () := by
  cases r with
  | ok u => cases u; rfl
  | error _ => cases h

private def firstRepeatStep (acc : Option Address × Std.HashSet Address) (a : Address) :
    Option Address × Std.HashSet Address :=
  match acc.1 with
  | some _ => acc
  | none => if acc.2.contains a then (some a, acc.2) else (none, acc.2.insert a)

private theorem foldl_firstRepeatStep_of_nodup :
    ∀ (l pre : List Address) (s : Std.HashSet Address),
      (∀ x, s.contains x = true ↔ x ∈ pre) →
      (pre ++ l).Nodup →
      (l.foldl firstRepeatStep (none, s)).1 = none
  | [], _, _, _, _ => rfl
  | x :: l, pre, s, hs, hn => by
    simp only [List.foldl_cons]
    have hxnot : x ∉ pre := by
      intro hmem
      have hnd := List.nodup_append.mp hn
      exact hnd.2.2 x hmem x (List.mem_cons.mpr (Or.inl rfl)) rfl
    have hsc : s.contains x = false := by
      cases hc : s.contains x with
      | false => rfl
      | true => exact absurd ((hs x).mp hc) hxnot
    simp only [firstRepeatStep, hsc, Bool.false_eq_true, ↓reduceIte]
    have hs' : ∀ y, (s.insert x).contains y = true ↔ y ∈ pre ++ [x] := by
      intro y
      rw [Std.HashSet.contains_insert, Bool.or_eq_true, hs y, beq_iff_eq,
        List.mem_append, List.mem_singleton]
      constructor
      · rintro (rfl | hy)
        · exact Or.inr rfl
        · exact Or.inl hy
      · rintro (hy | rfl)
        · exact Or.inr hy
        · exact Or.inl rfl
    have hn' : ((pre ++ [x]) ++ l).Nodup := by simpa [List.append_assoc] using hn
    exact foldl_firstRepeatStep_of_nodup l (pre ++ [x]) (s.insert x) hs' hn'

private theorem firstRepeat_eq_none_of_nodup {as : List Address} (h : as.Nodup) :
    RoleTable.firstRepeat as = none :=
  foldl_firstRepeatStep_of_nodup as [] {} (by simp) (by simpa using h)

private theorem synthRoleTable_addrs_nodup :
    (synthRoleTable.bound.toList.map (·.2)).Nodup := by
  have hInj : ∀ {r s : Role},
      synthAddr 0x01 r.idx.toUInt8 = synthAddr 0x01 s.idx.toUInt8 → r = s := by
    intro r s h
    have hbyte : some r.idx.toUInt8 = some s.idx.toUInt8 := by
      have h1 := congrArg (fun a : Address => a.hash.data.toList[1]?) h
      simpa [synthAddr] using h1
    have h8 : r.idx.toUInt8 = s.idx.toUInt8 := Option.some.inj hbyte
    have hnat : r.idx = s.idx := by
      rw [← RoleTable.idx_toUInt8 r, ← RoleTable.idx_toUInt8 s, h8]
    exact Role.idx_inj hnat
  have hRoleNodup : Role.all.Nodup := by
    rw [List.Nodup, List.pairwise_iff_getElem]
    intro i j hi hj hlt heq
    have hi' : Role.ofIdx? i = some Role.all[i] := by
      simp [Role.ofIdx?, List.getElem?_eq_getElem hi]
    have hj' : Role.ofIdx? j = some Role.all[j] := by
      simp [Role.ofIdx?, List.getElem?_eq_getElem hj]
    have h1 := Role.idx_ofIdx? hi'
    have h2 := Role.idx_ofIdx? hj'
    rw [heq] at h1
    omega
  have hMap : ∀ {l : List Role}, l.Nodup →
      (l.map fun r => synthAddr 0x01 r.idx.toUInt8).Nodup := by
    intro l hl
    induction hl with
    | nil => exact List.Pairwise.nil
    | @cons a as ha _ ih =>
      refine List.Pairwise.cons ?_ ih
      intro b hb heq
      rcases List.mem_map.mp hb with ⟨s, hs, rfl⟩
      exact ha s hs (hInj heq)
  simpa [synthRoleTable, Function.comp_def] using hMap hRoleNodup

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
theorem synthRoleTable_check : synthRoleTable.check = .ok () := by
  unfold RoleTable.check
  rw [firstRepeat_eq_none_of_nodup synthRoleTable_addrs_nodup]
  exact eq_ok_unit_of_isOkUnit (by decide +kernel)

theorem synthRoleTable_wf : synthRoleTable.wf = true := by
  rw [RoleTable.wf, synthRoleTable_check]
  rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Every declaration in `synthDecls` passes the install-anchor / compiler-trust kind check. -/
theorem synthDecls_anchors_ok :
    synthDecls.all (fun d => d.anchorMismatch?.isNone) = true := by
  decide +kernel

/-! ### 2. Decidable post-install checks (`EnvWF`, `BaseKit`, `Shapes`) -/

private def constWFCheck (trie : Ix.Kernel.FinalTrie .anon) (c : ConstantInfo .anon) : Bool :=
  let cv := c.toConstantVal
  !Ix.Kernel.hasFvarFO cv.type &&
  Ix.Kernel.exprAllLevelParamsDefinedFO cv.levelParams cv.type &&
  Ix.Kernel.constsResolveIdx trie 0 cv.type &&
  Ix.Kernel.looseBVarsBoundedFO 0 cv.type &&
  (match c with
   | .defnInfo cv v _ =>
     !Ix.Kernel.hasFvarFO v && Ix.Kernel.exprAllLevelParamsDefinedFO cv.levelParams v &&
     Ix.Kernel.constsResolveIdx trie 0 v && Ix.Kernel.looseBVarsBoundedFO 0 v
   | .recInfo cv _ _ rules =>
     rules.all fun r =>
       !Ix.Kernel.hasFvarFO r.rhs && Ix.Kernel.exprAllLevelParamsDefinedFO cv.levelParams r.rhs &&
       Ix.Kernel.constsResolveIdx trie 0 r.rhs && Ix.Kernel.looseBVarsBoundedFO 0 r.rhs &&
       (match r.fire with | .nested _ _ => false | _ => true)
   | .projInfo tbl =>
     tbl.bodies.size == tbl.numFields &&
     tbl.bodies.toList.all fun b =>
       !Ix.Kernel.hasFvarFO b && Ix.Kernel.exprAllLevelParamsDefinedFO tbl.levelParams b &&
       Ix.Kernel.constsResolveIdx trie 0 b && Ix.Kernel.looseBVarsBoundedFO (tbl.numParams + 1) b
   | .indInfo cv caps =>
     (!caps.unitlike || (cv.type.stripPis caps.unitParams).isSome) &&
     (!caps.eta || (cv.type.stripPis caps.etaParams).isSome)
   | _ => true)

def envWFCheck (trie : Ix.Kernel.FinalTrie .anon) (env : Env .anon) : Bool :=
  env.consts.all (constWFCheck trie)

theorem envWFCheck_sound {trie : Ix.Kernel.FinalTrie .anon} {env : Env .anon}
    (hag : Ix.Kernel.EnvAgree trie 0 env) (h : envWFCheck trie env = true) :
    Ix.Kernel.EnvWF env := by
  intro c hc
  have h1 := List.all_eq_true.mp h c hc
  unfold constWFCheck at h1
  simp only [Bool.and_eq_true, Bool.not_eq_true', Ix.Kernel.hasFvarFO_eq,
    Ix.Kernel.exprAllLevelParamsDefinedFO_eq, Ix.Kernel.constsResolveIdx_eq hag,
    Ix.Kernel.looseBVarsBoundedFO_eq, and_assoc] at h1
  obtain ⟨ht1, ht2, ht3, ht4, hkind⟩ := h1
  refine ⟨ht1, ht2, ht3, ht4, ?_, ?_, ?_, ?_⟩
  · intro cv v hint heq
    subst heq
    simp only [Bool.and_eq_true, Bool.not_eq_true', Ix.Kernel.hasFvarFO_eq,
      Ix.Kernel.exprAllLevelParamsDefinedFO_eq, Ix.Kernel.constsResolveIdx_eq hag,
      Ix.Kernel.looseBVarsBoundedFO_eq, and_assoc] at hkind
    obtain ⟨hv1, hv2, hv3, hv4⟩ := hkind
    exact ⟨hv1, hv2, hv3, hv4⟩
  · intro cv mI rP rules heq r hr
    subst heq
    have hr' := List.all_eq_true.mp hkind r hr
    simp only [Bool.and_eq_true, Bool.not_eq_true', Ix.Kernel.hasFvarFO_eq,
      Ix.Kernel.exprAllLevelParamsDefinedFO_eq, Ix.Kernel.constsResolveIdx_eq hag,
      Ix.Kernel.looseBVarsBoundedFO_eq, and_assoc] at hr'
    obtain ⟨hr1, hr2, hr3, hr4, hr5⟩ := hr'
    refine ⟨hr1, hr2, hr3, hr4, ?_⟩
    intro lvls pins hfire
    rw [hfire] at hr5
    exact nomatch hr5
  · intro tbl heq
    subst heq
    simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at hkind
    refine ⟨hkind.1, ?_⟩
    intro i b hb
    have hmem : b ∈ tbl.bodies.toList := by
      have hlt : i < tbl.bodies.size := by
        cases hget : tbl.bodies[i]? with
        | none => rw [hget] at hb; cases hb
        | some _ => exact (Array.getElem?_eq_some_iff.mp hget).1
      have heqb : tbl.bodies[i] = b := by
        have := Array.getElem?_eq_getElem hlt
        rw [this] at hb
        exact Option.some.inj hb
      rw [← heqb]
      exact Array.getElem_mem_toList hlt
    have hb' := List.all_eq_true.mp hkind.2 b hmem
    simp only [Bool.and_eq_true, Bool.not_eq_true', Ix.Kernel.hasFvarFO_eq,
      Ix.Kernel.exprAllLevelParamsDefinedFO_eq, Ix.Kernel.constsResolveIdx_eq hag,
      Ix.Kernel.looseBVarsBoundedFO_eq, and_assoc] at hb'
    obtain ⟨hb1, hb2, hb3, hb4⟩ := hb'
    exact ⟨hb1, hb2, hb3, hb4⟩
  · intro cv caps heq
    subst heq
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hkind
    constructor
    · intro hu
      rcases hkind.1 with hne | hok
      · rw [hu] at hne; cases hne
      · exact hok
    · intro he
      rcases hkind.2 with hne | hok
      · rw [he] at hne; cases hne
      · exact hok

private def boolStoredCheck (env : Env .anon) (k : KKey) (ty : KExpr) : Bool :=
  match env.find? k with
  | some ci => ci.toConstantVal.levelParams.isEmpty && decide (ci.toConstantVal.type = ty)
  | none => false

private theorem boolStored_of_check {env : Env .anon} {k : KKey} {ty : KExpr}
    (h : boolStoredCheck env k ty = true) :
    ∃ ci, env.find? k = some ci ∧ ci.toConstantVal.levelParams = [] ∧ ci.toConstantVal.type = ty := by
  unfold boolStoredCheck at h
  cases hf : env.find? k with
  | none => rw [hf] at h; cases h
  | some ci =>
    rw [hf] at h
    dsimp only at h
    simp only [Bool.and_eq_true, List.isEmpty_iff] at h
    exact ⟨ci, rfl, h.1, of_decide_eq_true h.2⟩

def baseKitCheck (env : Env .anon) : Bool :=
  decide (env.find? eqName = some eqA) &&
  decide (env.find? eqReflName = some eqReflA) &&
  decide (env.find? natName = some natA) &&
  decide (env.find? natZeroName = some natZeroA) &&
  decide (env.find? natSuccName = some natSuccA) &&
  Ix.Kernel.natLitSupported env &&
  Ix.Kernel.natOpStoredOk env natPredName &&
  Ix.Kernel.Rules.natBinOpNames.all (fun k => Ix.Kernel.natOpStoredOk env k) &&
  boolStoredCheck env boolName kType &&
  boolStoredCheck env boolTrueName kBool &&
  boolStoredCheck env boolFalseName kBool

theorem baseKit_of_check {env : Env .anon} (hwf : Ix.Kernel.EnvWF env)
    (h : baseKitCheck env = true) : BaseKit env := by
  unfold baseKitCheck at h
  simp only [Bool.and_eq_true, and_assoc] at h
  obtain ⟨hEq, hEqR, hNat, hNatZ, hNatS, hNatLit, hPred, hOps, hBool, hTrue, hFalse⟩ := h
  obtain ⟨ciT, hfT, hlpT, htyT⟩ := boolStored_of_check hTrue
  obtain ⟨ciF, hfF, hlpF, htyF⟩ := boolStored_of_check hFalse
  exact
    { storeClosed := Ix.Kernel.StoreClosed.of_envWF hwf
      wf := hwf
      eqStored := of_decide_eq_true hEq
      eqReflStored := of_decide_eq_true hEqR
      natStored := of_decide_eq_true hNat
      natZeroStored := of_decide_eq_true hNatZ
      natSuccStored := of_decide_eq_true hNatS
      natLit := hNatLit
      natPredOk := hPred
      natOpsOk := fun r hr => List.all_eq_true.mp hOps (.role r) hr
      boolPinned := boolStored_of_check hBool
      boolCtorsStored := ⟨⟨ciT, hfT, hlpT⟩, ⟨ciF, hfF, hlpF⟩⟩
      boolCtorsTyped := ⟨⟨ciT, hfT, htyT⟩, ⟨ciF, hfF, htyF⟩⟩ }

def iffEnvCheck (env : Env .anon) : Bool :=
  Ix.Kernel.stdAxiomOk env propextA

theorem iffPinned_of_check {env : Env .anon} (h : iffEnvCheck env = true) :
    IffPinned env := by
  intro cvA hnm hmp
  unfold Ix.Kernel.stdAxiomOk
  simp only [hnm, ↓reduceIte, hmp]
  unfold iffEnvCheck Ix.Kernel.stdAxiomOk at h
  have hpe : (propextA (md := .anon)).name = propextName := by decide
  have hmp0 : Ix.Kernel.ConstantVal.matchesPin (propextA (md := .anon)) propextA = true := by decide
  simp only [hpe, ↓reduceIte, hmp0] at h
  exact h

def nonemptyEnvCheck (env : Env .anon) : Bool :=
  Ix.Kernel.stdAxiomOk env choiceA

theorem nonemptyPinned_of_check {env : Env .anon} (h : nonemptyEnvCheck env = true) :
    NonemptyPinned env := by
  intro cvA hnm hmp
  unfold Ix.Kernel.stdAxiomOk
  have hne : cvA.name ≠ propextName := by rw [hnm]; decide
  simp only [hne, ↓reduceIte, hnm, hmp]
  unfold nonemptyEnvCheck Ix.Kernel.stdAxiomOk at h
  have hne0 : (choiceA (md := .anon)).name ≠ propextName := by decide
  have hch0 : (choiceA (md := .anon)).name = choiceName := by decide
  have hmp0 : Ix.Kernel.ConstantVal.matchesPin (choiceA (md := .anon)) choiceA = true := by decide
  simp only [hne0, ↓reduceIte, hch0, hmp0] at h
  exact h

private def roleExactTyCheck (trie : Ix.Kernel.FinalTrie .anon) (r : Role) : Bool :=
  match Ix.Kernel.indexedFind? trie 0 (.role r), roleSpecLevels r, roleTypeExact r with
  | some ci, some n, some T0 =>
    !ci.isTowerEntry &&
    ci.toConstantVal.levelParams.length == n &&
    posOf ci.toConstantVal.levelParams ci.toConstantVal.type == T0
  | _, _, _ => false

private theorem roleExactTy_of_check {trie : Ix.Kernel.FinalTrie .anon} {env : Env .anon} {r : Role}
    (hag : Ix.Kernel.EnvAgree trie 0 env)
    (h : roleExactTyCheck trie r = true) : RoleExactTy env r := by
  unfold roleExactTyCheck at h
  rw [hag] at h
  cases hf : env.find? (.role r) with
  | none => rw [hf] at h; cases h
  | some ci =>
    cases hlv : roleSpecLevels r with
    | none => rw [hf, hlv] at h; cases h
    | some n =>
      cases hrt : roleTypeExact r with
      | none => rw [hf, hlv, hrt] at h; cases h
      | some T0 =>
        rw [hf, hlv, hrt] at h
        dsimp only at h
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, and_assoc] at h
        obtain ⟨hnt, hlen, hty⟩ := h
        refine ⟨ci, T0, hf, hnt, ?_, hrt, ?_⟩
        · rw [hlv, hlen]
        · rw [hty]; exact .refl

private def eqnValidCheck (trie : Ix.Kernel.FinalTrie .anon) (env : Env .anon) (fuel : Nat)
    (r : Role) (e : Ix.Kernel.Equation .anon) (certKey? : Option KKey) : Bool :=
  match certKey? with
  | none =>
    e.hyps.isEmpty &&
    (match Ix.Kernel.isDefEqSilent .verified env fuel 0 (eqnsSideExact e e.lhs) (eqnsSideExact e e.rhs) with
     | .ok true => true
     | _ => false)
  | some kThm =>
    match Ix.Kernel.indexedFind? trie 0 kThm, roleSpecLevels r with
    | some ci, some n =>
      !ci.isTowerEntry &&
      ci.toConstantVal.levelParams.length == n &&
      posOf ci.toConstantVal.levelParams ci.toConstantVal.type == eqnsStmtExact e
    | _, _ => false

private theorem eqnValid_of_check {trie : Ix.Kernel.FinalTrie .anon} {env : Env .anon}
    {fuel : Nat} {r : Role} {e : Ix.Kernel.Equation .anon} {certKey? : Option KKey}
    (hag : Ix.Kernel.EnvAgree trie 0 env)
    (h : eqnValidCheck trie env fuel r e certKey? = true) : EqnValid env r e := by
  unfold eqnValidCheck at h
  cases certKey? with
  | none =>
    dsimp only at h
    simp only [Bool.and_eq_true] at h
    cases hde : Ix.Kernel.isDefEqSilent .verified env fuel 0 (eqnsSideExact e e.lhs) (eqnsSideExact e e.rhs) with
    | error _ => rw [hde] at h; cases h.2
    | ok b =>
      cases b with
      | false => rw [hde] at h; cases h.2
      | true => exact Or.inl ⟨h.1, Ix.Kernel.fueledOpsSilent_defeq_rules (pre := false) hde⟩
  | some kThm =>
    dsimp only at h
    rw [hag] at h
    cases hf : env.find? kThm with
    | none => rw [hf] at h; cases h
    | some ci =>
      cases hlv : roleSpecLevels r with
      | none => rw [hf, hlv] at h; cases h
      | some n =>
        rw [hf, hlv] at h
        dsimp only at h
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, and_assoc] at h
        obtain ⟨hnt, hlen, hty⟩ := h
        refine Or.inr ⟨kThm, ci, hf, hnt, ?_, ?_⟩
        · rw [hlv, hlen]
        · rw [hty]; exact .refl

private def eqnsListCheck (trie : Ix.Kernel.FinalTrie .anon) (env : Env .anon) (fuel : Nat)
    (r : Role) (es : List (Ix.Kernel.Equation .anon)) (cs : List (Option KKey)) : Bool :=
  match es, cs with
  | [], [] => true
  | e :: es', c :: cs' => eqnValidCheck trie env fuel r e c && eqnsListCheck trie env fuel r es' cs'
  | _, _ => false

private theorem eqnsList_of_check {trie : Ix.Kernel.FinalTrie .anon} {env : Env .anon}
    {fuel : Nat} {r : Role} (hag : Ix.Kernel.EnvAgree trie 0 env) :
    ∀ {es : List (Ix.Kernel.Equation .anon)} {cs : List (Option KKey)},
      eqnsListCheck trie env fuel r es cs = true →
      ∀ e ∈ es, EqnValid env r e
  | [], [], _, _, he => by cases he
  | [], _ :: _, h, _, _ => by cases h
  | _ :: _, [], h, _, _ => by cases h
  | e0 :: es', c :: cs', h, e, he => by
    simp only [eqnsListCheck, Bool.and_eq_true] at h
    rcases List.mem_cons.mp he with rfl | hmem
    · exact eqnValid_of_check hag h.1
    · exact eqnsList_of_check hag h.2 e hmem

def roleShapeCheck (trie : Ix.Kernel.FinalTrie .anon) (env : Env .anon)
    (fuel : Nat) (r : Role) : Bool :=
  (if roleSpecKindNat r == 5 then
     roleExactTyCheck trie r &&
     (eqnsAnchorsOf r).all (roleExactTyCheck trie) &&
     eqnsListCheck trie env fuel r (eqnsOfRole r) (eqnsCertsOf r)
   else true) &&
  (if roleSpecKindNat r == 1 && anchorWalked r then
     roleExactTyCheck trie r
   else true)

theorem roleShape_of_check {trie : Ix.Kernel.FinalTrie .anon} {env : Env .anon}
    {fuel : Nat} {r : Role} (hag : Ix.Kernel.EnvAgree trie 0 env)
    (h : roleShapeCheck trie env fuel r = true) :
    EqnsRoleShape env r := by
  unfold roleShapeCheck at h
  simp only [Bool.and_eq_true] at h
  constructor
  · intro h5
    have h5b : (roleSpecKindNat r == 5) = true := by simp [h5]
    have hL := h.1
    simp only [h5b, ↓reduceIte] at hL
    simp only [Bool.and_eq_true, and_assoc] at hL
    obtain ⟨hrty, hanc, heqns⟩ := hL
    refine ⟨roleExactTy_of_check hag hrty, ?_, eqnsList_of_check hag heqns⟩
    intro ar har
    exact roleExactTy_of_check hag (List.all_eq_true.mp hanc ar har)
  · intro h1 haw
    have h1b : (roleSpecKindNat r == 1) = true ∧ anchorWalked r = true := ⟨by simp [h1], haw⟩
    have hR := h.2
    simp only [h1b, ↓reduceIte] at hR
    exact roleExactTy_of_check hag hR

def eqnsBatch1 : List Role :=
  [.decidableDecide, .ofDecideEqTrue, .ofDecideEqFalse, .natDecEq, .natDecLe, .natDecLt,
   .ifThenElse, .bitVecToNat, .bitVecUlt, .listAppend]

def eqnsBatch2 : List Role :=
  [.intNegOfNat, .intSubNatNat, .intNeg, .intAdd, .intSub, .intMul, .intNatAbs,
   .intEdiv, .intEmod, .intPow]

def eqnsBatch3 : List Role :=
  [.intDecEq, .intDecLe, .intDecLt, .intBmod, .intBdiv,
   .stringDecEq, .stringToByteArray, .stringAppend,
   .charUtf8Size, .stringUtf8ByteSize, .stringBack]

set_option maxRecDepth 100000 in
theorem eqns_batches_cover (r : Role) (h46 : 46 ≤ groupOf r) :
    r ∈ eqnsBatch1 ∨ r ∈ eqnsBatch2 ∨ r ∈ eqnsBatch3 := by
  cases r <;> first | exact absurd h46 (by decide) | decide

/-! ### 3. Compositional `checkDeclsSilentPreFrom` + kernel-reducible `Level.leq` refinement -/

private theorem silentBind_mono {α β : Type}
    {x₁ x₂ : Ix.Kernel.SilentM .anon α} {f₁ f₂ : α → Ix.Kernel.SilentM .anon β} {r : β}
    (hx : ∀ a, x₁ = .ok a → x₂ = .ok a)
    (hf : ∀ a, f₁ a = .ok r → f₂ a = .ok r)
    (h : (x₁ >>= f₁) = .ok r) : (x₂ >>= f₂) = .ok r := by
  cases h1 : x₁ with
  | error _ => rw [h1, Ix.Kernel.SilentM.error_bind] at h; exact nomatch h
  | ok a =>
    rw [h1, Ix.Kernel.SilentM.ok_bind] at h
    rw [hx a h1, Ix.Kernel.SilentM.ok_bind]
    exact hf a h

/-- Kernel-reducible restriction of `Level.leq` to the 3 trivial field-sort pairs
checked by `decidableSpec`, `intSpec`, and `listSpec` (`0 ≤ 1`, `1 ≤ 1`, `u+1 ≤ u+1`). -/
private def leqWhitelisted (u s : Level) : Ix.Kernel.SilentM .anon Bool :=
  if (u == lvl0 && s == lvl1) || (u == lvl1 && s == lvl1) ||
     (u == .succ lvlU0 && s == .succ lvlU0) then .ok true
  else .error ()

private theorem level_leq_zero_one : Ix.Kernel.Level.leq lvl0 lvl1 = some true := by
  unfold Ix.Kernel.Level.leq Ix.Kernel.Level.defaultFuel
  rw [show Ix.Kernel.Level.simplify lvl0 = .zero by decide,
      show Ix.Kernel.Level.simplify lvl1 = .succ .zero by decide]
  rw [show (10000 : Nat) = 9999 + 1 from rfl, Ix.Kernel.Level.leqCore]
  decide

private theorem level_leq_one_one : Ix.Kernel.Level.leq lvl1 lvl1 = some true := by
  unfold Ix.Kernel.Level.leq Ix.Kernel.Level.defaultFuel
  rw [show Ix.Kernel.Level.simplify lvl1 = .succ .zero by decide]
  rw [show (10000 : Nat) = 9999 + 1 from rfl, Ix.Kernel.Level.leqCore]
  simp only [show ¬(Level.succ Level.zero = Level.zero ∧ (0 : Int) ≥ 0) by decide,
    show ¬(Level.succ Level.zero = Level.zero ∧ (0 : Int) < 0) by decide, ↓reduceIte,
    Ix.Kernel.Level.rest]
  rw [show (9999 : Nat) = 9998 + 1 from rfl, Ix.Kernel.Level.leqCore]
  simp only [show ¬(Level.zero = Level.zero ∧ ((0 : Int) - 1) ≥ 0) by decide,
    show ¬(Level.succ Level.zero = Level.zero ∧ ((0 : Int) - 1) < 0) by decide, ↓reduceIte,
    Ix.Kernel.Level.rest]
  rw [show (9998 : Nat) = 9997 + 1 from rfl, Ix.Kernel.Level.leqCore]
  decide

private theorem level_leq_succU_succU :
    Ix.Kernel.Level.leq (.succ lvlU0) (.succ lvlU0) = some true := by
  unfold Ix.Kernel.Level.leq Ix.Kernel.Level.defaultFuel
  rw [show Ix.Kernel.Level.simplify (.succ lvlU0) = .succ (.param 0) by decide]
  rw [show (10000 : Nat) = 9999 + 1 from rfl, Ix.Kernel.Level.leqCore]
  simp only [show ¬(Level.succ (.param 0) = Level.zero ∧ (0 : Int) ≥ 0) by decide,
    show ¬(Level.succ (.param 0) = Level.zero ∧ (0 : Int) < 0) by decide, ↓reduceIte,
    Ix.Kernel.Level.rest]
  rw [show (9999 : Nat) = 9998 + 1 from rfl, Ix.Kernel.Level.leqCore]
  simp only [show ¬(Level.param 0 = Level.zero ∧ ((0 : Int) - 1) ≥ 0) by decide,
    show ¬(Level.succ (.param 0) = Level.zero ∧ ((0 : Int) - 1) < 0) by decide, ↓reduceIte,
    Ix.Kernel.Level.rest]
  rw [show (9998 : Nat) = 9997 + 1 from rfl, Ix.Kernel.Level.leqCore]
  simp only [show ¬(Level.param 0 = Level.zero ∧ (((0 : Int) - 1) + 1) ≥ 0) by decide,
    show ¬(Level.param 0 = Level.zero ∧ (((0 : Int) - 1) + 1) < 0) by decide, ↓reduceIte,
    Ix.Kernel.Level.rest]
  decide

private theorem leqWhitelisted_refines (F : Nat) (pre : Bool) (u s : Level) (b : Bool)
    (h : leqWhitelisted u s = .ok b) :
    (Ix.Kernel.fueledOpsSilent (md := .anon) .verified F pre).leqLevel u s = .ok b := by
  unfold leqWhitelisted at h
  split at h
  · rename_i hcond
    obtain rfl := Ix.Kernel.SilentM.ok.inj h
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcond
    unfold Ix.Kernel.fueledOpsSilent
    dsimp only
    rcases hcond with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
    · rw [level_leq_zero_one]; rfl
    · rw [level_leq_one_one]; rfl
    · rw [level_leq_succU_succU]; rfl
  · exact nomatch h

private def opsFastLeq (F : Nat) (pre : Bool) :
    Ix.Kernel.CheckerOps .anon (Ix.Kernel.SilentM .anon) :=
  { Ix.Kernel.fueledOpsSilent .verified F pre with
    leqLevel := leqWhitelisted }

/-- The whitelisted level comparison refines the plain one, and nothing else
differs: the installer's runs at `opsFastLeq` refine its runs at the plain
silent operations (`Ix.Kernel.refineRelX`, `BlockRel/Nat.lean`). -/
private theorem opsFastLeq_opsRelAt (F : Nat) (pre : Bool) (env : Env .anon) :
    Ix.Kernel.OpsRelAt Ix.Kernel.refineRelX env (opsFastLeq F pre)
      (Ix.Kernel.fueledOpsSilent .verified F pre) :=
  Ix.Kernel.refineRelX_opsAt
    (o₁ := opsFastLeq F pre) (o₂ := Ix.Kernel.fueledOpsSilent .verified F pre)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun u v b h => leqWhitelisted_refines F pre u v b h) env

/-! Kernel-reducible `Expr.data`-free twin of `checkBlockPure`:
    Waves 1–9 packed `opaque mixHash`/`mixHash32` into `Expr.data`, making
    `Expr.bvarB`, `Expr.fvarB`, and `Expr.hasLooseBVarB` irreducible to `decide +kernel`.
    These thin wrappers substitute `Expr.bvarBound`, `Expr.fvarRange`, and `Expr.hasLooseBVar`
    and prove exact functional equality to `Ix.Kernel.checkBlockPure`. -/

private theorem wit_bind_congr {α β : Type} {x₁ x₂ : Ix.Kernel.SilentM .anon α}
    {f₁ f₂ : α → Ix.Kernel.SilentM .anon β}
    (hx : x₁ = x₂) (hf : ∀ a, f₁ a = f₂ a) : (x₁ >>= f₁) = (x₂ >>= f₂) := by
  subst hx; cases x₁ with
  | error _ => rfl
  | ok a => exact hf a

private theorem wit_throw_bind_congr {α β : Type} {e₁ e₂ : Ix.Kernel.CheckError .anon}
    {f₁ f₂ : α → Ix.Kernel.SilentM .anon β} :
    ((throw e₁ : Ix.Kernel.SilentM .anon α) >>= f₁) =
      ((throw e₂ : Ix.Kernel.SilentM .anon α) >>= f₂) := rfl

private theorem wit_ite_congr {P : Prop} [Decidable P] {α : Type} {a₁ a₂ b₁ b₂ : α}
    (ha : P → a₁ = a₂) (hb : ¬ P → b₁ = b₂) :
    (if P then a₁ else b₁) = (if P then a₂ else b₂) := by
  by_cases h : P
  · simp only [h, ↓reduceIte]; exact ha h
  · simp only [h, ↓reduceIte]; exact hb h

private theorem wit_ite_congr2 {P Q : Prop} [Decidable P] [Decidable Q] {α : Type}
    {a₁ a₂ b₁ b₂ : α} (hpq : P ↔ Q) (ha : P → a₁ = a₂) (hb : ¬ P → b₁ = b₂) :
    (if P then a₁ else b₁) = (if Q then a₂ else b₂) := by
  by_cases h : P
  · have hq : Q := hpq.mp h
    simp only [h, hq, ↓reduceIte]; exact ha h
  · have hq : ¬ Q := fun h' => h (hpq.mpr h')
    simp only [h, hq, ↓reduceIte]; exact hb h

private def structUsedLaterRed (cty : KExpr) (nP j : Nat) : Bool :=
  match cty.stripPis (nP + j + 1) with
  | some (_, rest) => rest.hasLooseBVar 0
  | none => false

private theorem structUsedLaterRed_eq (cty : KExpr) (nP j : Nat) :
    structUsedLaterRed cty nP j = Ix.Kernel.structUsedLater cty nP j := by
  unfold structUsedLaterRed Ix.Kernel.structUsedLater
  cases cty.stripPis (nP + j + 1) with
  | none => rfl
  | some p => exact (Ix.Kernel.Expr.hasLooseBVarB_eq 0 p.2).symm

private def structProjGuardsRed (cty : KExpr) (nP nF : Nat) (sorts : List Level) : List Level :=
  (List.range nF).map fun i =>
    (List.range i).foldl
      (fun acc j =>
        if structUsedLaterRed cty nP j then .max acc (sorts.getD j .zero)
        else acc)
      (sorts.getD i .zero)

private theorem structProjGuardsRed_eq (cty : KExpr) (nP nF : Nat) (sorts : List Level) :
    structProjGuardsRed cty nP nF sorts = Ix.Kernel.structProjGuards cty nP nF sorts := by
  unfold structProjGuardsRed Ix.Kernel.structProjGuards
  simp only [structUsedLaterRed_eq]

private def nestCtorsPureRed (ctx : Ix.Kernel.NestCtx .anon)
    (ops : (Ix.Kernel.CheckerOps .anon) (Ix.Kernel.SilentM .anon)) (env : Env .anon)
    (rec : KExpr → List (Ix.Kernel.NestHole .anon) → Nat → Nat → KExpr →
      Ix.Kernel.NestState .anon →
      Ix.Kernel.SilentM .anon (Ix.Kernel.NestFieldKind × KExpr × Ix.Kernel.NestState .anon))
    (prog : List (Ix.Kernel.NestHole .anon)) (hi : Nat) (us : List Level) (ds : List KExpr)
    (names : List KKey) (holes : List KExpr) :
    List (ConstantVal .anon × Nat) → Ix.Kernel.NestState .anon →
      Ix.Kernel.SilentM .anon (List (List Ix.Kernel.NestFieldKind × KExpr) × Ix.Kernel.NestState .anon)
  | [], st => pure ([], st)
  | (cv, nF) :: cs, st => do
    let crest ← Ix.Kernel.unwrapOr
      (Ix.Kernel.PureEval.nestCrestPure names us ds holes
        (cv.type.instantiateLevelParams cv.levelParams us))
      (.invalid "")
    let ty ← ops.inferType env hi crest
    let _ ← ops.ensureSort env hi ty
    let (ks, nds, cur, st) ← Ix.Kernel.nestFields (rec crest) prog hi (.invalid "") nF 0 crest st
    if (List.range nF).any (fun i => ks.getD i .ordinary != .ordinary &&
        structUsedLaterRed (Ix.Kernel.closeTelescope nds hi cur) 0 i) then
      throw (.invalid "")
    unless Ix.Kernel.nestResHead cur && cur.getAppArgs.all (fun x => !x.nestOcc ctx.names ctx.nP hi) do
      throw (.invalid "")
    unless nds.all (fun b => b.1.memberFree ctx.names) &&
        cur.getAppArgs.all (fun x => x.memberFree ctx.names) do
      throw (.invalid "")
    let st := { st with ctorNfs := st.ctorNfs.push (Ix.Kernel.PureEval.nestCtorNfPure ctx prog hi us ds cv nds cur) }
    let (os, st) ← nestCtorsPureRed ctx ops env rec prog hi us ds names holes cs st
    pure ((ks, Ix.Kernel.closeTelescope nds hi cur) :: os, st)

private theorem nestCtorsPureRed_eq (ctx : Ix.Kernel.NestCtx .anon)
    (ops : (Ix.Kernel.CheckerOps .anon) (Ix.Kernel.SilentM .anon)) (env : Env .anon)
    (rec : KExpr → List (Ix.Kernel.NestHole .anon) → Nat → Nat → KExpr →
      Ix.Kernel.NestState .anon →
      Ix.Kernel.SilentM .anon (Ix.Kernel.NestFieldKind × KExpr × Ix.Kernel.NestState .anon))
    (prog : List (Ix.Kernel.NestHole .anon)) (hi : Nat) (us : List Level) (ds : List KExpr)
    (names : List KKey) (holes : List KExpr) :
    ∀ cs st,
      nestCtorsPureRed ctx ops env rec prog hi us ds names holes cs st =
        Ix.Kernel.PureEval.nestCtorsPure ctx ops env rec prog hi us ds names holes cs st
  | [], _ => rfl
  | (cv, nF) :: cs, st => by
    unfold nestCtorsPureRed Ix.Kernel.PureEval.nestCtorsPure
    simp only [structUsedLaterRed_eq]
    refine wit_bind_congr rfl fun crest => ?_
    refine wit_bind_congr rfl fun ty => ?_
    refine wit_bind_congr rfl fun _ => ?_
    refine wit_bind_congr rfl fun ⟨ks, nds, cur, st1⟩ => ?_
    refine wit_ite_congr (fun _ => wit_throw_bind_congr) fun _ => ?_
    refine wit_ite_congr (fun _ => ?_) (fun _ => wit_throw_bind_congr)
    refine wit_ite_congr (fun _ => ?_) (fun _ => wit_throw_bind_congr)
    exact wit_bind_congr
      (nestCtorsPureRed_eq ctx ops env rec prog hi us ds names holes cs _) fun _ => rfl

private def nestRootPureRed (ops : (Ix.Kernel.CheckerOps .anon) (Ix.Kernel.SilentM .anon))
    (env : Env .anon) (ctx : Ix.Kernel.NestCtx .anon) (holes : List KExpr) :
    List (List (ConstantVal .anon × Nat)) → Ix.Kernel.NestState .anon →
      Ix.Kernel.SilentM .anon (List (List (List Ix.Kernel.NestFieldKind × KExpr)) × Ix.Kernel.NestState .anon)
  | [], st => pure ([], st)
  | cs :: css, st => do
    let (o, st) ← nestCtorsPureRed ctx ops env
      (fun crest => Ix.Kernel.PureEval.nestPosPure ops env ctx (Ix.Kernel.PureEval.whnfWalkFuelPure crest))
      [] (ctx.hiAt 0) (ctx.lps.map .param) ctx.params ctx.names holes cs st
    let (os, st) ← nestRootPureRed ops env ctx holes css st
    pure (o :: os, st)

private theorem nestRootPureRed_eq (ops : (Ix.Kernel.CheckerOps .anon) (Ix.Kernel.SilentM .anon))
    (env : Env .anon) (ctx : Ix.Kernel.NestCtx .anon) (holes : List KExpr) :
    ∀ css st,
      nestRootPureRed ops env ctx holes css st =
        Ix.Kernel.PureEval.nestRootPure ops env ctx holes css st
  | [], _ => rfl
  | cs :: css, st => by
    unfold nestRootPureRed Ix.Kernel.PureEval.nestRootPure
    refine wit_bind_congr
      (nestCtorsPureRed_eq ctx ops env _ _ _ _ _ _ _ cs st) fun ⟨o, st'⟩ => ?_
    exact wit_bind_congr
      (nestRootPureRed_eq ops env ctx holes css st') fun _ => rfl

private def checkBlockPositivityPureRed (ops : (Ix.Kernel.CheckerOps .anon) (Ix.Kernel.SilentM .anon))
    (env₁ : Env .anon) (find? : KKey → Option (ConstantInfo .anon)) (p : Ix.Kernel.BlockParts .anon)
    (cvTas : List (ConstantVal .anon)) (ctorsAs : List (List (ConstantVal .anon × Nat))) :
    Ix.Kernel.SilentM .anon
      (List (List (List Ix.Kernel.NestFieldKind)) × List (List KExpr) × Ix.Kernel.NestState .anon) := do
  let (ctx, holes) ← Ix.Kernel.blockNestCtx p.toBlockShape cvTas find?
  Ix.Kernel.PureEval.nestUniformPure ctx (p.members.map (·.ctors))
  Ix.Kernel.PureEval.nestUniformPure ctx ctorsAs
  let (outs, st) ← nestRootPureRed ops env₁ ctx holes ctorsAs {}
  Ix.Kernel.PureEval.checkAbsCtorSortsAllPure ops env₁ ctx ctorsAs outs
  pure (outs.map (·.map (·.1)), outs.map (·.map (·.2)), st)

private theorem checkBlockPositivityPureRed_eq
    (ops : (Ix.Kernel.CheckerOps .anon) (Ix.Kernel.SilentM .anon))
    (env₁ : Env .anon) (find? : KKey → Option (ConstantInfo .anon)) (p : Ix.Kernel.BlockParts .anon)
    (cvTas : List (ConstantVal .anon)) (ctorsAs : List (List (ConstantVal .anon × Nat))) :
    checkBlockPositivityPureRed ops env₁ find? p cvTas ctorsAs =
      Ix.Kernel.PureEval.checkBlockPositivityPure ops env₁ find? p cvTas ctorsAs := by
  unfold checkBlockPositivityPureRed Ix.Kernel.PureEval.checkBlockPositivityPure
  refine wit_bind_congr rfl fun ⟨ctx, holes⟩ => ?_
  refine wit_bind_congr rfl fun _ => ?_
  refine wit_bind_congr rfl fun _ => ?_
  exact wit_bind_congr
    (nestRootPureRed_eq ops env₁ ctx holes ctorsAs {}) fun _ => rfl

private def classKeyOfPureRed (ops : (Ix.Kernel.CheckerOps .anon) (Ix.Kernel.SilentM .anon))
    (env : Env .anon) (nP : Nat) (params : List KExpr) (k : Ix.Kernel.ClassKey .anon) :
    Ix.Kernel.SilentM .anon (Ix.Kernel.ClassKey .anon) := do
  let k := Ix.Kernel.PureEval.classKeyCanonPure params k
  unless k.ds.all (fun x => x.bvarBound == 0 && x.fvarRange ≤ nP) do throw (.invalid "")
  let ds ← k.ds.mapM (ops.annotate env nP)
  pure { k with ds := ds }

private theorem classKeyOfPureRed_eq (ops : (Ix.Kernel.CheckerOps .anon) (Ix.Kernel.SilentM .anon))
    (env : Env .anon) (nP : Nat) (params : List KExpr) (k : Ix.Kernel.ClassKey .anon) :
    classKeyOfPureRed ops env nP params k =
      Ix.Kernel.PureEval.classKeyOfPure ops env nP params k := by
  unfold classKeyOfPureRed Ix.Kernel.PureEval.classKeyOfPure
  simp only [Ix.Kernel.Expr.bvarB_eq, Ix.Kernel.Expr.fvarB_eq]

private def checkBlockClassesPureRed (ops : (Ix.Kernel.CheckerOps .anon) (Ix.Kernel.SilentM .anon))
    (env₁ : Env .anon) (p : Ix.Kernel.BlockShape .anon) (params : List KExpr)
    (ctorsAs : List (List (ConstantVal .anon × Nat))) :
    Ix.Kernel.SilentM .anon
      (Ix.Kernel.ClassRead .anon × List (Ix.Kernel.TargetMajor .anon) × List (Ix.Kernel.AuxClassEntry .anon)) := do
  let rd ← Ix.Kernel.unwrapOr (Ix.Kernel.classRead p.nP (Ix.Kernel.PureEval.classNPcOfPure p env₁) p.recs) (.invalid "")
  let keys ← rd.classes.mapM (classKeyOfPureRed ops env₁ p.nP params)
  let Ms ← Ix.Kernel.PureEval.classMajorsPure ops env₁ p ctorsAs params keys
  unless (Ms.take p.k).map (·.member) == (List.range p.k).map some do throw (.invalid "")
  let outMs := Ms.drop p.k
  unless outMs.all (·.member.isNone) do throw (.invalid "")
  let auxList ← Ix.Kernel.PureEval.computeAuxClassesPure env₁.find? p.memberNames p.nP params p.allCtors p.recs.length
  let gotAux : List (Ix.Kernel.AuxClassEntry .anon) := outMs.map fun M => ⟨M.ind, M.lvls, M.ds⟩
  Ix.Kernel.checkAuxClassesMatch auxList gotAux
  unless Ix.Kernel.auxMatesAgree auxList gotAux do throw (.invalid "")
  unless p.recs.length == Ms.length && rd.recCls == List.range Ms.length do throw (.invalid "")
  pure (rd, Ms, auxList)

private theorem checkBlockClassesPureRed_eq
    (ops : (Ix.Kernel.CheckerOps .anon) (Ix.Kernel.SilentM .anon))
    (env₁ : Env .anon) (p : Ix.Kernel.BlockShape .anon) (params : List KExpr)
    (ctorsAs : List (List (ConstantVal .anon × Nat))) :
    checkBlockClassesPureRed ops env₁ p params ctorsAs =
      Ix.Kernel.PureEval.checkBlockClassesPure ops env₁ p params ctorsAs := by
  unfold checkBlockClassesPureRed Ix.Kernel.PureEval.checkBlockClassesPure
  refine wit_bind_congr rfl fun rd => ?_
  have hm : rd.classes.mapM (classKeyOfPureRed ops env₁ p.nP params) =
      rd.classes.mapM (Ix.Kernel.PureEval.classKeyOfPure ops env₁ p.nP params) := by
    have hfun : classKeyOfPureRed ops env₁ p.nP params =
        Ix.Kernel.PureEval.classKeyOfPure ops env₁ p.nP params :=
      funext (classKeyOfPureRed_eq ops env₁ p.nP params)
    rw [hfun]
  exact wit_bind_congr hm fun _ => rfl

private def checkBlockTablesPureRed (p : Ix.Kernel.BlockShape .anon) :
    List (Ix.Kernel.MemberShape .anon × List (ConstantVal .anon × Nat) × List (List Level)) →
      Env .anon → Ix.Kernel.SilentM .anon (Env .anon)
  | [], env => pure env
  | (ms, ctorsA, sortss) :: rest, env => do
    let env' ←
      (match ctorsA, sortss with
       | [cA], [sorts] =>
         if ms.nIdx == 0 then
           Ix.Kernel.checkStructProjTable ms.cvT.name cA.1.name p.lps p.nP cA.2 p.resSort
             (structProjGuardsRed cA.1.type p.nP cA.2 sorts) 1 cA.1 env
         else pure env
       | _, _ => pure env)
    checkBlockTablesPureRed p rest env'

private theorem checkBlockTablesPureRed_eq (p : Ix.Kernel.BlockShape .anon) :
    ∀ items env,
      checkBlockTablesPureRed p items env =
        (Ix.Kernel.checkBlockTables p items env : Ix.Kernel.SilentM .anon (Env .anon))
  | [], _ => rfl
  | (ms, ctorsA, sortss) :: rest, env => by
    unfold checkBlockTablesPureRed Ix.Kernel.checkBlockTables
    refine wit_bind_congr ?_ fun env' => checkBlockTablesPureRed_eq p rest env'
    cases ctorsA with
    | nil => rfl
    | cons cA csA =>
      cases csA with
      | cons _ _ => rfl
      | nil =>
        cases sortss with
        | nil => rfl
        | cons s ss =>
          cases ss with
          | cons _ _ => rfl
          | nil =>
            dsimp only
            rw [structProjGuardsRed_eq]

private def checkBlockPassPureRed (ops : (Ix.Kernel.CheckerOps .anon) (Ix.Kernel.SilentM .anon))
    (env : Env .anon) (p₀ : Ix.Kernel.BlockParts .anon) (isRec : Bool) :
    Ix.Kernel.SilentM .anon (Ix.Kernel.BlockPass .anon (Env .anon)) := do
  let (env₁, cvTas, p₁) ← Ix.Kernel.PureEval.checkBlockIndsPure ops env p₀ isRec
  let pC := p₀.complete p₁
  let (ctorsAs, sortsss, singleCtorSub) ← Ix.Kernel.checkBlockCtors ops env env₁ pC.toBlockShape
    (pC.members.zip cvTas)
  let (ctx, holes) ← Ix.Kernel.blockNestCtx pC.toBlockShape cvTas env₁.find?
  let (rd, Ms, auxList) ← checkBlockClassesPureRed ops env₁ pC.toBlockShape ctx.params ctorsAs
  let (kinds, nfs, pos) ← checkBlockPositivityPureRed ops env₁ env₁.find? pC cvTas ctorsAs
  let st ← Ix.Kernel.PureEval.nestSeedsPure ops env₁ ctx
    (Ix.Kernel.PureEval.classSeedsPure ctx holes Ms) pos
  pure ⟨env₁, cvTas, pC, ctorsAs, sortsss, singleCtorSub, kinds, nfs, ctx.params, rd, Ms, auxList,
    st.ctorNfs⟩

private theorem checkBlockPassPureRed_eq
    (ops : (Ix.Kernel.CheckerOps .anon) (Ix.Kernel.SilentM .anon))
    (env : Env .anon) (p₀ : Ix.Kernel.BlockParts .anon) (isRec : Bool) :
    checkBlockPassPureRed ops env p₀ isRec =
      Ix.Kernel.PureEval.checkBlockPassPure ops env p₀ isRec := by
  unfold checkBlockPassPureRed Ix.Kernel.PureEval.checkBlockPassPure
  refine wit_bind_congr rfl fun ⟨env₁, cvTas, p₁⟩ => ?_
  refine wit_bind_congr rfl fun ⟨ctorsAs, sortsss, singleCtorSub⟩ => ?_
  refine wit_bind_congr rfl fun ⟨ctx, holes⟩ => ?_
  refine wit_bind_congr (checkBlockClassesPureRed_eq ..) fun ⟨rd, Ms, auxList⟩ => ?_
  exact wit_bind_congr (checkBlockPositivityPureRed_eq ..) fun _ => rfl

private def checkBlockTailPureRed (ops : (Ix.Kernel.CheckerOps .anon) (Ix.Kernel.SilentM .anon))
    (block : List (ConstantInfo .anon)) (q : Ix.Kernel.BlockPass .anon (Env .anon)) :
    Ix.Kernel.SilentM .anon (Env .anon) := do
  let p := q.p
  let _isorts ← Ix.Kernel.checkBlockIdxSorts ops q.env₁ p.toBlockShape (p.members.zip q.cvTas)
  let env₂ := Ix.Kernel.consBlockCtors p.nP q.ctorsAs q.env₁
  let (out, envR, _cvRis) ← Ix.Kernel.PureEval.genRecCheckPure ops env₂ p.toBlockShape
    (Ix.Kernel.blockNestedBit p.toBlockShape q.kinds) q.singleCtorSub q.params q.tbl.toList
    q.rd q.cls q.auxList q.cvTas block
  Ix.Kernel.PureEval.streamRecsCheckPure ops envR p.toBlockShape q.auxList.length p.recs out
  let env₃ := Ix.Kernel.consBlockRecsT env₂.find? (·.constsResolve env₂) p.toBlockShape 0 out env₂
  checkBlockTablesPureRed p.toBlockShape (p.members.zip (q.ctorsAs.zip q.sortsss)) env₃

private theorem checkBlockTailPureRed_eq
    (ops : (Ix.Kernel.CheckerOps .anon) (Ix.Kernel.SilentM .anon))
    (block : List (ConstantInfo .anon)) (q : Ix.Kernel.BlockPass .anon (Env .anon)) :
    checkBlockTailPureRed ops block q =
      Ix.Kernel.PureEval.checkBlockTailPure ops block q := by
  unfold checkBlockTailPureRed Ix.Kernel.PureEval.checkBlockTailPure
  refine wit_bind_congr rfl fun _ => ?_
  refine wit_bind_congr rfl fun ⟨out, envR, cvRis⟩ => ?_
  refine wit_bind_congr rfl fun _ => ?_
  exact checkBlockTablesPureRed_eq _ _ _

private def checkBlockPureRed (ops : (Ix.Kernel.CheckerOps .anon) (Ix.Kernel.SilentM .anon))
    (env : Env .anon) (block : List (ConstantInfo .anon)) (p₀ : Ix.Kernel.BlockParts .anon) :
    Ix.Kernel.SilentM .anon (Env .anon) := do
  unless (p₀.allCtors.map (·.1.name)).Nodup ∧ p₀.memberNames.Nodup do
    throw (.invalid "")
  unless !p₀.memberNames.contains boolTrueName && !p₀.memberNames.contains boolFalseName do
    throw (.invalid "")
  let q ← checkBlockPassPureRed ops env p₀ (Ix.Kernel.PureEval.blockRawRecPure p₀)
  checkBlockTailPureRed ops block q

private theorem checkBlockPureRed_eq
    (ops : (Ix.Kernel.CheckerOps .anon) (Ix.Kernel.SilentM .anon))
    (env : Env .anon) (block : List (ConstantInfo .anon)) (p₀ : Ix.Kernel.BlockParts .anon) :
    checkBlockPureRed ops env block p₀ = Ix.Kernel.checkBlockPure ops env block p₀ := by
  unfold checkBlockPureRed Ix.Kernel.checkBlockPure
  refine wit_ite_congr2 Iff.rfl (fun _ => ?_) (fun _ => wit_throw_bind_congr)
  refine wit_ite_congr2 Iff.rfl (fun _ => ?_) (fun _ => wit_throw_bind_congr)
  refine wit_bind_congr (checkBlockPassPureRed_eq ..) fun q => ?_
  exact checkBlockTailPureRed_eq ops block q

def checkDeclFastLeq (F : Nat) (ev : Evidences .anon)
    (env : Env .anon) (dp : Declaration .anon × Bool) : Ix.Kernel.SilentM .anon (Env .anon) :=
  match dp.1 with
  | .indDecl block nP => do
    unless Ix.Kernel.indShapeOk env.find? block do .error ()
    match Ix.Kernel.basisPinHit block with
    | some kind => Ix.Kernel.checkBasisDeclSilent env kind
    | none =>
      if Ix.Kernel.indParamsOk nP block then
        match Ix.Kernel.blockPartsPure? nP block with
        | some p => checkBlockPureRed (opsFastLeq F false) env block p
        | none => .error ()
      else .error ()
  | _ => Ix.Kernel.checkDeclSilentPre .verified F ev env dp

private theorem checkDeclFastLeq_refines {F : Nat} {ev : Evidences .anon}
    {env env' : Env .anon} {dp : Declaration .anon × Bool}
    (h : checkDeclFastLeq F ev env dp = .ok env') :
    Ix.Kernel.checkDeclSilentPre .verified F ev env dp = .ok env' := by
  obtain ⟨d, pre⟩ := dp
  cases d with
  | indDecl block nP =>
    unfold checkDeclFastLeq at h
    unfold Ix.Kernel.checkDeclSilentPre Ix.Kernel.checkDeclSilentWith at ⊢
    dsimp only at h ⊢
    cases hsh : Ix.Kernel.indShapeOk env.find? block with
    | false =>
      simp only [hsh, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
        Ix.Kernel.SilentM.error_bind, Ix.Kernel.SilentM.seqRight_error] at h
      exact nomatch h
    | true =>
      simp only [hsh, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Ix.Kernel.SilentM.pure_eq, Ix.Kernel.SilentM.ok_bind, Ix.Kernel.SilentM.seqRight_ok] at h ⊢
      cases hpin : Ix.Kernel.basisPinHit block with
      | some kind => simp only [hpin] at h ⊢; exact h
      | none =>
        simp only [hpin] at h ⊢
        cases hnp : Ix.Kernel.indParamsOk nP block with
        | false => simp only [hnp, Bool.false_eq_true, ↓reduceIte] at h; exact nomatch h
        | true =>
          simp only [hnp, ↓reduceIte] at h ⊢
          cases hbp : Ix.Kernel.blockPartsPure? nP block with
          | none => simp only [hbp] at h; exact nomatch h
          | some p =>
            simp only [hbp] at h ⊢
            rw [Ix.Kernel.blockPartsPure?_eq] at hbp
            simp only [hbp]
            rw [checkBlockPureRed_eq, Ix.Kernel.checkBlockPure_eq] at h
            exact Ix.Kernel.checkBlock_refine (opsFastLeq_opsRelAt F false) h
  | defnDecl _ _ _ | thmDecl _ _ | opaqueDecl _ _ | axiomDecl _ | basisDecl _ | quotDecl _ _ =>
    exact h

def checkDeclsFastLeq (F : Nat) (ev : Evidences .anon)
    (env₀ : Env .anon) (ds : List (Declaration .anon × Bool)) : Ix.Kernel.SilentM .anon (Env .anon) :=
  ds.foldlM (checkDeclFastLeq F ev) env₀

theorem checkDeclsFastLeq_refines {F : Nat} {ev : Evidences .anon} :
    ∀ {ds : List (Declaration .anon × Bool)} {env₀ env' : Env .anon},
      checkDeclsFastLeq F ev env₀ ds = .ok env' →
      Ix.Kernel.checkDeclsSilentPreFrom .verified F ev env₀ ds = .ok env'
  | [], _, _, h => h
  | dp :: ds, env₀, env', h => by
    simp only [checkDeclsFastLeq, Ix.Kernel.checkDeclsSilentPreFrom, List.foldlM] at h ⊢
    exact silentBind_mono (fun _ => checkDeclFastLeq_refines)
      (fun _ => checkDeclsFastLeq_refines) h

theorem checkDeclsSilentPreFrom_append_map {F : Nat} {ev : Evidences .anon}
    {env₀ env₁ env₂ : Env .anon} {ds₁ ds₂ : List (Declaration .anon)}
    (h₁ : Ix.Kernel.checkDeclsSilentPreFrom .verified F ev env₀ (ds₁.map (·, true)) = .ok env₁)
    (h₂ : Ix.Kernel.checkDeclsSilentPreFrom .verified F ev env₁ (ds₂.map (·, true)) = .ok env₂) :
    Ix.Kernel.checkDeclsSilentPreFrom .verified F ev env₀ ((ds₁ ++ ds₂).map (·, true)) = .ok env₂ := by
  rw [List.map_append]
  unfold Ix.Kernel.checkDeclsSilentPreFrom at h₁ h₂ ⊢
  rw [List.foldlM_append, h₁, Ix.Kernel.SilentM.ok_bind]
  exact h₂

def isOkEnv (r : Ix.Kernel.SilentM .anon (Env .anon)) (expected : Env .anon) : Bool :=
  match r with
  | .ok e => Ix.Kernel.constantInfoListEqFO e.consts expected.consts
  | .error _ => false

theorem eq_ok_env_of_isOkEnv {r : Ix.Kernel.SilentM .anon (Env .anon)}
    {expected : Env .anon} (h : isOkEnv r expected = true) : r = .ok expected := by
  cases r with
  | error _ => cases h
  | ok e =>
    unfold isOkEnv at h
    dsimp only at h
    rw [Ix.Kernel.constantInfoListEqFO_eq] at h
    have heq : e.consts = expected.consts := eq_of_beq h
    cases e; cases expected
    dsimp only at heq
    subst heq
    rfl


end Ix.Kernel.Binding
