import IxCCAiur.KernelPrimWorldCheck
import IxCCAiur.BytesPrimCore
import IxCCAiur.CodecPrimCore
import IxCCAiur.ContainerPrimCore
import IxCCAiur.CompressionIntrinsicsDefs
import IxCCAiur.InlineFuse

/-! # Pure Executable Taxonomy, Lowering, Resolver, Validator & Linker Defs (`IxCCAiur.PrimLinkDefs`)

Separates all executable definitions of `KernelPrimLink`, `BytesPrimLink`, `CodecPrimLink`, and
`ContainerPrimLink` from their backward simulation proofs so `LinkPassesDefs` and `Driver` can
compile in parallel with all `*PrimSpec` and `*PrimLink` proofs. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.KernelPrimLink

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.AiurBackend.Lower
  (Expr Pat Fn natLimit moduleName qualified qualifyName qualifyPat qualifyExpr
   qualifyPatF qualifyExprF hasDoubleColon allDistinct allDistinct_iff_nodup
   isPlainExpr isPlainList isPlainArms isPlainExpr_qualifyExprF
   vE litE letE matchE callE funName entryName)
open IxCC.AiurBackend.TypedRep (u32Ty u64Ty Rep)
open IxCC.AiurBackend.TypedLower (LoweredProgram)
open IxCC.AiurBackend.InlineFuse (pruneUnreachable)
open IxCC.AiurBackend.WitnessIO (u8Ty byteStreamTy)
open IxCC.AiurBackend.CompressionIntrinsics
  (DataByteListSpec findDataByteListSpec AliasSpec LinkConfig
   usesGoldilocksLibrary usesBlake3Library usesStarkIOLibrary usesKzgIOLibrary
   usesIxvmIOLibrary checkCompressionWorld)
open IxCC.AiurBackend.KernelPrimSpec
  (limbListEnum limbsTy intValTy kernelPrimModule checkKernelPrimWorld)

/-! ## Section 1: Verified Kernel Primitive Taxonomy (`KernelPrimOp`) -/

/-- Family classification for demand-gating `KernelPrim` intrinsic lowering. -/
inductive KernelPrimFamily where
  | nat
  | int
  | bitvec
  | str
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Verified primitive operations backed by `KernelPrimSpec.kernelPrimModule`. -/
inductive KernelPrimOp where
  -- Multi-limb Nat arithmetic (18 ops)
  | natSucc
  | natPred
  | natAdd
  | natSub
  | natMul
  | natDiv
  | natMod
  | natDivMod
  | natPow
  | natGcd
  | natBeq
  | natBle
  | natBlt
  | natLand
  | natLor
  | natXor
  | natShl
  | natShr
  -- Signed Int multi-limb arithmetic (10 ops)
  | intNeg
  | intNatAbs
  | intAdd
  | intSub
  | intMul
  | intEdiv
  | intEmod
  | intBdiv
  | intBmod
  | intPow
  -- Arbitrary-width BitVec primitives (2 ops)
  | bitvecToNat
  | bitvecUlt
  -- String / Bytes::Stream & UTF-8 primitives (6 ops)
  | strEq
  | strAppend
  | strByteSize
  | strUtf8Valid
  | strUtf8Encode
  | strLastChar
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Parse `@[circuit_intrinsic "ixvm.prim.*"]` into a `KernelPrimOp`. -/
def KernelPrimOp.ofIntrinsicName? : String → Option KernelPrimOp
  | "ixvm.prim.nat_succ" => some .natSucc
  | "ixvm.prim.nat_pred" => some .natPred
  | "ixvm.prim.nat_add" => some .natAdd
  | "ixvm.prim.nat_sub" => some .natSub
  | "ixvm.prim.nat_mul" => some .natMul
  | "ixvm.prim.nat_div" => some .natDiv
  | "ixvm.prim.nat_mod" => some .natMod
  | "ixvm.prim.nat_div_mod" => some .natDivMod
  | "ixvm.prim.nat_pow" => some .natPow
  | "ixvm.prim.nat_gcd" => some .natGcd
  | "ixvm.prim.nat_beq" => some .natBeq
  | "ixvm.prim.nat_ble" => some .natBle
  | "ixvm.prim.nat_blt" => some .natBlt
  | "ixvm.prim.nat_land" => some .natLand
  | "ixvm.prim.nat_lor" => some .natLor
  | "ixvm.prim.nat_xor" => some .natXor
  | "ixvm.prim.nat_shl" => some .natShl
  | "ixvm.prim.nat_shr" => some .natShr
  | "ixvm.prim.int_neg" => some .intNeg
  | "ixvm.prim.int_nat_abs" => some .intNatAbs
  | "ixvm.prim.int_add" => some .intAdd
  | "ixvm.prim.int_sub" => some .intSub
  | "ixvm.prim.int_mul" => some .intMul
  | "ixvm.prim.int_ediv" => some .intEdiv
  | "ixvm.prim.int_emod" => some .intEmod
  | "ixvm.prim.int_bdiv" => some .intBdiv
  | "ixvm.prim.int_bmod" => some .intBmod
  | "ixvm.prim.int_pow" => some .intPow
  | "ixvm.prim.bitvec_to_nat" => some .bitvecToNat
  | "ixvm.prim.bitvec_ult" => some .bitvecUlt
  | "ixvm.prim.str_eq" => some .strEq
  | "ixvm.prim.str_append" => some .strAppend
  | "ixvm.prim.str_byte_size" => some .strByteSize
  | "ixvm.prim.str_utf8_valid" => some .strUtf8Valid
  | "ixvm.prim.str_utf8_encode" => some .strUtf8Encode
  | "ixvm.prim.str_last_char" => some .strLastChar
  | _ => none

/-- Canonical `@[circuit_intrinsic "..."]` name of a `KernelPrimOp`. -/
def KernelPrimOp.intrinsicName : KernelPrimOp → String
  | .natSucc => "ixvm.prim.nat_succ"
  | .natPred => "ixvm.prim.nat_pred"
  | .natAdd => "ixvm.prim.nat_add"
  | .natSub => "ixvm.prim.nat_sub"
  | .natMul => "ixvm.prim.nat_mul"
  | .natDiv => "ixvm.prim.nat_div"
  | .natMod => "ixvm.prim.nat_mod"
  | .natDivMod => "ixvm.prim.nat_div_mod"
  | .natPow => "ixvm.prim.nat_pow"
  | .natGcd => "ixvm.prim.nat_gcd"
  | .natBeq => "ixvm.prim.nat_beq"
  | .natBle => "ixvm.prim.nat_ble"
  | .natBlt => "ixvm.prim.nat_blt"
  | .natLand => "ixvm.prim.nat_land"
  | .natLor => "ixvm.prim.nat_lor"
  | .natXor => "ixvm.prim.nat_xor"
  | .natShl => "ixvm.prim.nat_shl"
  | .natShr => "ixvm.prim.nat_shr"
  | .intNeg => "ixvm.prim.int_neg"
  | .intNatAbs => "ixvm.prim.int_nat_abs"
  | .intAdd => "ixvm.prim.int_add"
  | .intSub => "ixvm.prim.int_sub"
  | .intMul => "ixvm.prim.int_mul"
  | .intEdiv => "ixvm.prim.int_ediv"
  | .intEmod => "ixvm.prim.int_emod"
  | .intBdiv => "ixvm.prim.int_bdiv"
  | .intBmod => "ixvm.prim.int_bmod"
  | .intPow => "ixvm.prim.int_pow"
  | .bitvecToNat => "ixvm.prim.bitvec_to_nat"
  | .bitvecUlt => "ixvm.prim.bitvec_ult"
  | .strEq => "ixvm.prim.str_eq"
  | .strAppend => "ixvm.prim.str_append"
  | .strByteSize => "ixvm.prim.str_byte_size"
  | .strUtf8Valid => "ixvm.prim.str_utf8_valid"
  | .strUtf8Encode => "ixvm.prim.str_utf8_encode"
  | .strLastChar => "ixvm.prim.str_last_char"

/-- Target qualified function name in `KernelPrimSpec.kernelPrimModule`. -/
def KernelPrimOp.qualifiedCall : KernelPrimOp → String
  | .natSucc => "KernelPrim::klimbs_succ"
  | .natPred => "KernelPrim::klimbs_dec"
  | .natAdd => "KernelPrim::klimbs_add"
  | .natSub => "KernelPrim::klimbs_sub"
  | .natMul => "KernelPrim::klimbs_mul"
  | .natDiv => "KernelPrim::klimbs_div"
  | .natMod => "KernelPrim::klimbs_mod"
  | .natDivMod => "KernelPrim::klimbs_div_mod"
  | .natPow => "KernelPrim::klimbs_pow"
  | .natGcd => "KernelPrim::klimbs_gcd"
  | .natBeq => "KernelPrim::klimbs_beq"
  | .natBle => "KernelPrim::klimbs_le"
  | .natBlt => "KernelPrim::klimbs_lt"
  | .natLand => "KernelPrim::klimbs_land"
  | .natLor => "KernelPrim::klimbs_lor"
  | .natXor => "KernelPrim::klimbs_xor"
  | .natShl => "KernelPrim::klimbs_shl"
  | .natShr => "KernelPrim::klimbs_shr"
  | .intNeg => "KernelPrim::int_neg"
  | .intNatAbs => "KernelPrim::int_nat_abs"
  | .intAdd => "KernelPrim::int_add"
  | .intSub => "KernelPrim::int_sub"
  | .intMul => "KernelPrim::int_mul"
  | .intEdiv => "KernelPrim::int_ediv"
  | .intEmod => "KernelPrim::int_emod"
  | .intBdiv => "KernelPrim::int_bdiv"
  | .intBmod => "KernelPrim::int_bmod"
  | .intPow => "KernelPrim::int_pow"
  | .bitvecToNat => "KernelPrim::bitvec_to_nat"
  | .bitvecUlt => "KernelPrim::bitvec_ult"
  | .strEq => "KernelPrim::bytestream_eq"
  | .strAppend => "KernelPrim::bytestream_concat"
  | .strByteSize => "KernelPrim::bytestream_len"
  | .strUtf8Valid => "KernelPrim::utf8_validate"
  | .strUtf8Encode => "KernelPrim::utf8_encode_prepend"
  | .strLastChar => "KernelPrim::utf8_last_codepoint"

/-- Primitive family of `op`. -/
def KernelPrimOp.family : KernelPrimOp → KernelPrimFamily
  | .natSucc | .natPred | .natAdd | .natSub | .natMul | .natDiv | .natMod | .natDivMod
  | .natPow | .natGcd | .natBeq | .natBle | .natBlt | .natLand | .natLor | .natXor | .natShl | .natShr =>
    .nat
  | .intNeg | .intNatAbs | .intAdd | .intSub | .intMul | .intEdiv | .intEmod
  | .intBdiv | .intBmod | .intPow =>
    .int
  | .bitvecToNat | .bitvecUlt =>
    .bitvec
  | .strEq | .strAppend | .strByteSize | .strUtf8Valid | .strUtf8Encode | .strLastChar =>
    .str

/-- Operand arity of `op`. -/
def KernelPrimOp.arity : KernelPrimOp → Nat
  | .natSucc | .natPred | .intNeg | .intNatAbs
  | .strByteSize | .strUtf8Valid | .strLastChar => 1
  | .bitvecUlt => 3
  | _ => 2

/-- Canonical Formal Aiur parameter types of `op.qualifiedCall`. -/
def KernelPrimOp.canonicalParamTys : KernelPrimOp → List Lower.Ty
  | .natSucc | .natPred => [limbsTy]
  | .natAdd | .natSub | .natMul | .natDiv | .natMod | .natDivMod
  | .natPow | .natGcd | .natBeq | .natBle | .natBlt | .natLand | .natLor | .natXor | .natShl | .natShr =>
    [limbsTy, limbsTy]
  | .intNeg | .intNatAbs => [intValTy]
  | .intAdd | .intSub | .intMul | .intEdiv | .intEmod => [intValTy, intValTy]
  | .intBdiv | .intBmod | .intPow => [intValTy, limbsTy]
  | .bitvecToNat => [limbsTy, limbsTy]
  | .bitvecUlt => [limbsTy, limbsTy, limbsTy]
  | .strEq | .strAppend => [byteStreamTy, byteStreamTy]
  | .strByteSize | .strUtf8Valid | .strLastChar => [byteStreamTy]
  | .strUtf8Encode => [.field, byteStreamTy]

/-- Canonical Formal Aiur return type of `op.qualifiedCall`. -/
def KernelPrimOp.canonicalResultTy : KernelPrimOp → Lower.Ty
  | .natSucc | .natPred | .natAdd | .natSub | .natMul | .natDiv | .natMod
  | .natPow | .natGcd | .natLand | .natLor | .natXor | .natShl | .natShr
  | .intNatAbs | .bitvecToNat => limbsTy
  | .natDivMod => .tuple [limbsTy, limbsTy]
  | .natBeq | .natBle | .natBlt | .bitvecUlt | .strEq | .strByteSize | .strLastChar => .field
  | .intNeg | .intAdd | .intSub | .intMul | .intEdiv | .intEmod
  | .intBdiv | .intBmod | .intPow => intValTy
  | .strAppend | .strUtf8Encode => byteStreamTy
  | .strUtf8Valid => .tuple []

/-- True iff `op` supports the direct scalar `Field` (`< 2^56`) `Nat` ABI via
`KernelPrim::klimbs_{of_field,to_field}`. -/
def KernelPrimOp.isScalarNatOp : KernelPrimOp → Bool
  | .natSucc | .natPred | .natAdd | .natSub | .natMul | .natDiv | .natMod
  | .natPow | .natGcd | .natBeq | .natBle | .natBlt | .natLand | .natLor | .natXor | .natShl | .natShr =>
    true
  | _ => false

/-- True iff `op` is a scalar `Nat` comparison returning `0`/`1` directly in `Field`. -/
def KernelPrimOp.isScalarBoolNatOp : KernelPrimOp → Bool
  | .natBeq | .natBle | .natBlt => true
  | _ => false

/-- Exact pure Lean `Nat` semantics for all 17 scalar `Nat` ops. -/
def KernelPrimOp.evalScalarNat : KernelPrimOp → List Nat → Option Nat
  | .natSucc, [a] => some (a + 1)
  | .natPred, [a] => some (a - 1)
  | .natAdd, [a, b] => some (a + b)
  | .natSub, [a, b] => some (a - b)
  | .natMul, [a, b] => some (a * b)
  | .natDiv, [a, b] => some (a / b)
  | .natMod, [a, b] => some (a % b)
  | .natPow, [a, b] => some (a ^ b)
  | .natGcd, [a, b] => some (Nat.gcd a b)
  | .natBeq, [a, b] => some (if a = b then 1 else 0)
  | .natBle, [a, b] => some (if a ≤ b then 1 else 0)
  | .natBlt, [a, b] => some (if a < b then 1 else 0)
  | .natLand, [a, b] => some (Nat.land a b)
  | .natLor, [a, b] => some (Nat.lor a b)
  | .natXor, [a, b] => some (Nat.xor a b)
  | .natShl, [a, b] => some (Nat.shiftLeft a b)
  | .natShr, [a, b] => some (Nat.shiftRight a b)
  | _, _ => none

theorem KernelPrimOp.ofIntrinsicName_intrinsicName (op : KernelPrimOp) :
    KernelPrimOp.ofIntrinsicName? op.intrinsicName = some op := by
  cases op <;> rfl

theorem KernelPrimOp.canonicalParamTys_length (op : KernelPrimOp) :
    op.canonicalParamTys.length = op.arity := by
  cases op <;> rfl

theorem KernelPrimOp.hasDoubleColon_qualifiedCall (op : KernelPrimOp) :
    hasDoubleColon op.qualifiedCall.toList = true := by
  cases op <;> decide

theorem qualifyName_kernelPrimOp (op : KernelPrimOp) :
    qualifyName op.qualifiedCall = op.qualifiedCall := by
  simp [qualifyName, op.hasDoubleColon_qualifiedCall]

/-! ## Section 2: `TypedRep` Adapter Descriptors, Generators & Proved Soundness -/

/-- Descriptor of a monomorphic `Prog::D<id>` limb-list enum (2 constructors: nullary `nilCtor`
and binary `consCtor` carrying either `UInt64::U64` (`limbIsU64 = true`) or `Field` (`false`)
plus a recursive `&D<id>` tail). -/
structure DataLimbListDesc where
  enumName : String
  nilCtor : String
  consCtor : String
  limbIsU64 : Bool := true
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Inspect `enums` for a `Prog::D<id>` limb-list enum matching `ty`. -/
def findDataLimbListDesc (enums : List Aiur.Generic.EnumDecl) (ty : Lower.Ty) :
    Option DataLimbListDesc :=
  match ty with
  | .named nm [] =>
    match enums.find? (·.name == nm) with
    | some ed =>
      if ed.typeParams.isEmpty && ed.constructors.length == 2 then
        match ed.constructors.find? (·.fields.isEmpty) with
        | some cNil =>
          match ed.constructors.find? (fun c => c.fields == [u64Ty, .ptr (.named nm [])]) with
          | some cCons =>
            some { enumName := nm, nilCtor := cNil.name, consCtor := cCons.name, limbIsU64 := true }
          | none =>
            match ed.constructors.find? (fun c => c.fields == [.field, .ptr (.named nm [])]) with
            | some cCons =>
              some { enumName := nm, nilCtor := cNil.name, consCtor := cCons.name, limbIsU64 := false }
            | none => none
        | none => none
      else none
    | none => none
  | _ => none

/-- Descriptor of a 2-constructor nullary `Bool`-like enum `Prog::D<id>`. -/
structure BoolEnumDesc where
  enumName : String
  falseCtor : String
  trueCtor : String
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Inspect `enums` for a 2-constructor nullary `Bool` enum matching `ty`.
Convention matches `TypedRep` constructor order: constructor 0 = `false`, constructor 1 = `true`. -/
def findBoolEnumDesc (enums : List Aiur.Generic.EnumDecl) (ty : Lower.Ty) :
    Option BoolEnumDesc :=
  match ty with
  | .named nm [] =>
    match enums.find? (·.name == nm) with
    | some ed =>
      if ed.typeParams.isEmpty then
        match ed.constructors with
        | [c0, c1] =>
          if c0.fields.isEmpty && c1.fields.isEmpty then
            some { enumName := nm, falseCtor := c0.name, trueCtor := c1.name }
          else none
        | _ => none
      else none
    | none => none
  | _ => none

/-- Descriptor of a 1-constructor 2-field struct `Prog::D<id>` (for `Prod` / signed `Int`),
either passed unboxed (`boxed = false`, `D<id>`) or pointer-boxed (`boxed = true`, `&D<id>`). -/
structure Prod2Desc where
  enumName : String
  mkCtor : String
  fstTy : Lower.Ty
  sndTy : Lower.Ty
  boxed : Bool := false
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Inspect `enums` for a 1-constructor 2-field struct matching `ty` (unboxed `D<id>` or
pointer-boxed `&D<id>`). -/
def findProd2Desc (enums : List Aiur.Generic.EnumDecl) (ty : Lower.Ty) :
    Option Prod2Desc :=
  let (nm?, boxed) := match ty with
    | .named nm [] => (some nm, false)
    | .ptr (.named nm []) => (some nm, true)
    | _ => (none, false)
  match nm? with
  | none => none
  | some nm =>
    if nm == Lower.objName || nm == Lower.objQName then none
    else match enums.find? (·.name == nm) with
      | some ed =>
        if ed.typeParams.isEmpty then
          match ed.constructors with
          | [cMk] =>
            match cMk.fields with
            | [t1, t2] =>
              some { enumName := nm, mkCtor := cMk.name, fstTy := t1, sndTy := t2, boxed }
            | _ => none
          | _ => none
        else none
      | none => none

/-- Helper name for converting a `Prog::D<id>` limb list to `KernelPrim` `Limbs`. -/
def dataLimbListToKlimbsName (d : DataLimbListDesc) : String :=
  if d.limbIsU64 then "_kp_d64_to_k_" ++ d.enumName else "_kp_df_to_k_" ++ d.enumName

/-- Helper name for converting `KernelPrim` `Limbs` back to a `Prog::D<id>` limb list. -/
def klimbsToDataLimbListName (d : DataLimbListDesc) : String :=
  if d.limbIsU64 then "_kp_k_to_d64_" ++ d.enumName else "_kp_k_to_df_" ++ d.enumName

/-- Body of the recursive `Prog::D<id> → Lists::List<UInt64::U64>` adapter chip. -/
def dataLimbListToKlimbsBody (d : DataLimbListDesc) : Expr :=
  matchE (vE "xs")
    [ (.construct (.named d.enumName []) d.nilCtor [],
       callE "KernelPrim::klimbs_nil" [])
    , (.construct (.named d.enumName []) d.consCtor [.bind "hd", .bind "tl"],
       letE "w" (if d.limbIsU64 then vE "hd" else callE "UInt64::from_field" [vE "hd"]) <|
       callE "KernelPrim::klimbs_cons"
         [vE "w", callE (dataLimbListToKlimbsName d) [.load (vE "tl")]]) ]

/-- Body of the recursive `Lists::List<UInt64::U64> → Prog::D<id>` adapter chip. -/
def klimbsToDataLimbListBody (d : DataLimbListDesc) : Expr :=
  .letValue (.tuple [.bind "tag", .bind "hd", .bind "tl"])
    (callE "KernelPrim::klimbs_step" [vE "xs"]) <|
  matchE (vE "tag")
    [ (.literal 0, .construct d.enumName (some []) d.nilCtor [])
    , (.wildcard,
       letE "h" (if d.limbIsU64 then vE "hd" else callE "UInt64::to_field" [vE "hd"]) <|
       .construct d.enumName (some []) d.consCtor
         [vE "h", .store (callE (klimbsToDataLimbListName d) [vE "tl"])]) ]

/-- Generated `Lower.Fn` converting `Prog::D<id>` limb lists to `KernelPrim` `Limbs`. -/
def dataLimbListToKlimbsFn (d : DataLimbListDesc) : Fn :=
  { name := dataLimbListToKlimbsName d
    typeParams := []
    params := [("xs", .named d.enumName [])]
    result := limbsTy
    body := dataLimbListToKlimbsBody d
    isInline := false }

/-- Generated `Lower.Fn` converting `KernelPrim` `Limbs` back to `Prog::D<id>` limb lists. -/
def klimbsToDataLimbListFn (d : DataLimbListDesc) : Fn :=
  { name := klimbsToDataLimbListName d
    typeParams := []
    params := [("xs", limbsTy)]
    result := .named d.enumName []
    body := klimbsToDataLimbListBody d
    isInline := false }

theorem isPlainExpr_dataLimbListToKlimbsBody (d : DataLimbListDesc) :
    isPlainExpr (dataLimbListToKlimbsBody d) = true := by
  unfold dataLimbListToKlimbsBody
  cases d.limbIsU64 <;> rfl

theorem isPlainExpr_klimbsToDataLimbListBody (d : DataLimbListDesc) :
    isPlainExpr (klimbsToDataLimbListBody d) = true := by
  unfold klimbsToDataLimbListBody
  cases d.limbIsU64 <;> rfl


/-! ## Section 3: Lowering Pass, Resolver, Validator & Plainness Preservation -/

private def dataByteListToStreamNameOf (s : DataByteListSpec) : String :=
  if s.tailIsObj then WitnessIO.tailObjByteListToStreamName s.desc s.headIsObj
  else if s.headIsObj then WitnessIO.objByteListToStreamName s.desc
  else WitnessIO.dataByteListToStreamName s.desc

private def streamToDataByteListNameOf (s : DataByteListSpec) : String :=
  if s.tailIsObj then WitnessIO.streamToTailObjByteListName s.desc s.headIsObj
  else if s.headIsObj then WitnessIO.streamToObjByteListName s.desc
  else WitnessIO.streamToDataByteListName s.desc

private def dataByteListToStreamFnsOf (s : DataByteListSpec) : List Fn :=
  if s.tailIsObj then
    [WitnessIO.objSpineToStreamFn s.desc, WitnessIO.tailObjByteListToStreamFn s.desc s.headIsObj]
  else if s.headIsObj then [WitnessIO.objByteListToStreamFn s.desc]
  else [WitnessIO.dataByteListToStreamFn s.desc]

private def streamToDataByteListFnsOf (s : DataByteListSpec) : List Fn :=
  if s.tailIsObj then
    [WitnessIO.streamToObjSpineFn s.desc, WitnessIO.streamToTailObjByteListFn s.desc s.headIsObj]
  else if s.headIsObj then [WitnessIO.streamToObjByteListFn s.desc]
  else [WitnessIO.streamToDataByteListFn s.desc]

private def wrapBoolResult (enums : List Aiur.Generic.EnumDecl) (resultTy : Lower.Ty)
    (raw : Expr) : Option Expr :=
  if resultTy == .field then some raw
  else if resultTy == Lower.objTy then some (Lower.natE raw)
  else
    match findBoolEnumDesc enums resultTy with
    | some bd =>
      some (matchE raw
        [ (.literal 0, .construct bd.enumName (some []) bd.falseCtor [])
        , (.wildcard, .construct bd.enumName (some []) bd.trueCtor []) ])
    | none => none

private def objHasBN (enums : List Aiur.Generic.EnumDecl) : Bool :=
  enums.any fun ed =>
    ed.name == Lower.objName && ed.constructors.any (·.name == "BN")

private def wrapLimbsToObjBN (raw : Expr) : Expr :=
  letE "_kp_bn_p" raw <|
  .letValue (.tuple [.bind "_kp_t0", .bind "_kp_lo", .bind "_kp_rest"])
    (callE "KernelPrim::klimbs_step" [vE "_kp_bn_p"]) <|
  matchE (vE "_kp_t0")
    [ (.literal 0, Lower.natE (litE 0))
    , (.wildcard,
        .letValue (.tuple [.bind "_kp_t1", .wildcard, .wildcard])
          (callE "KernelPrim::klimbs_step" [vE "_kp_rest"]) <|
        matchE (vE "_kp_t1")
          [ (.literal 0,
              matchE (callE "UInt8::to_field" [.index (vE "_kp_lo") 7])
                [ (.literal 0, Lower.natE (callE "UInt64::to_field" [vE "_kp_lo"]))
                , (.wildcard, Lower.mk "BN" [vE "_kp_bn_p"]) ])
          , (.wildcard, Lower.mk "BN" [vE "_kp_bn_p"]) ]) ]

private def unwrapLimbsParam (enums : List Aiur.Generic.EnumDecl)
    (p : String × Lower.Ty) : Option (Expr × (Expr → Expr)) :=
  if p.2 == limbsTy then some (vE p.1, id)
  else if p.2 == .field then some (callE "KernelPrim::klimbs_of_field" [vE p.1], id)
  else if p.2 == u32Ty then
    some (callE "KernelPrim::klimbs_of_field"
      [callE "UInt32::compact_field" [callE "UInt32::compact" [vE p.1]]], id)
  else if p.2 == u64Ty then some (callE "KernelPrim::klimbs_of_u64" [vE p.1], id)
  else if p.2 == Lower.objTy then
    let raw := "_kp_f_" ++ p.1
    if objHasBN enums then
      let bnv := "_kp_bn_" ++ p.1
      some (matchE (vE p.1)
        [ (Lower.pC "BN" [.bind bnv], vE bnv)
        , (Lower.pN (.bind raw), callE "KernelPrim::klimbs_of_field" [vE raw]) ], id)
    else
      some (callE "KernelPrim::klimbs_of_field" [vE raw],
        fun body => .letValue (Lower.pN (.bind raw)) (vE p.1) body)
  else
    match findDataLimbListDesc enums p.2 with
    | some d => some (callE (dataLimbListToKlimbsName d) [vE p.1], id)
    | none => none

private def wrapLimbsResult (enums : List Aiur.Generic.EnumDecl) (resultTy : Lower.Ty)
    (raw : Expr) : Option Expr :=
  if resultTy == limbsTy then some raw
  else if resultTy == .field then some (callE "KernelPrim::klimbs_to_field" [raw])
  else if resultTy == u32Ty then
    some (callE "UInt32::from_field" [callE "KernelPrim::klimbs_to_field" [raw]])
  else if resultTy == u64Ty then some (callE "KernelPrim::klimbs_to_u64" [raw])
  else if resultTy == Lower.objTy then
    some (if objHasBN enums then wrapLimbsToObjBN raw
          else Lower.natE (callE "KernelPrim::klimbs_to_field" [raw]))
  else
    match findDataLimbListDesc enums resultTy with
    | some d => some (callE (klimbsToDataLimbListName d) [raw])
    | none => none

private def unwrapStreamParam (enums : List Aiur.Generic.EnumDecl) (p : String × Lower.Ty) :
    Option Expr :=
  if p.2 == byteStreamTy then some (vE p.1)
  else
    match findDataByteListSpec enums p.2 with
    | some s => some (callE (dataByteListToStreamNameOf s) [vE p.1])
    | none => none

private def wrapStreamResult (enums : List Aiur.Generic.EnumDecl) (resultTy : Lower.Ty)
    (raw : Expr) : Option Expr :=
  if resultTy == byteStreamTy then some raw
  else
    match findDataByteListSpec enums resultTy with
    | some s => some (callE (streamToDataByteListNameOf s) [raw])
    | none => none

private def unwrapIntParam (enums : List Aiur.Generic.EnumDecl) (p : String × Lower.Ty) :
    Option (Expr × (Expr → Expr)) :=
  if p.2 == intValTy then some (vE p.1, id)
  else
    match findProd2Desc enums p.2 with
    | some pd =>
      let sv := "_kp_is_" ++ p.1
      let mv := "_kp_im_" ++ p.1
      let sExpr? : Option Expr :=
        if pd.fstTy == .field then some (vE sv)
        else match findBoolEnumDesc enums pd.fstTy with
          | some bd =>
            some (matchE (vE sv)
              [ (.construct (.named bd.enumName []) bd.falseCtor [], litE 0)
              , (.construct (.named bd.enumName []) bd.trueCtor [], litE 1) ])
          | none => none
      match sExpr?, unwrapLimbsParam enums (mv, pd.sndTy) with
      | some sE, some (mE, wrapM) =>
        let pat : Pat := .construct (.named pd.enumName []) pd.mkCtor [.bind sv, .bind mv]
        let scrut : Expr := if pd.boxed then .load (vE p.1) else vE p.1
        some (.tuple [sE, mE], fun body => .letValue pat scrut (wrapM body))
      | _, _ => none
    | none => none

private def wrapIntResult (enums : List Aiur.Generic.EnumDecl) (resultTy : Lower.Ty)
    (raw : Expr) : Option Expr :=
  if resultTy == intValTy then some raw
  else
    match findProd2Desc enums resultTy with
    | some pd =>
      match wrapBoolResult enums pd.fstTy (vE "_kp_rs"),
            wrapLimbsResult enums pd.sndTy (vE "_kp_rm") with
      | some sOut, some mOut =>
        let node : Expr := .construct pd.enumName (some []) pd.mkCtor [sOut, mOut]
        some <|
          .letValue (.tuple [.bind "_kp_rs", .bind "_kp_rm"]) raw
            (if pd.boxed then .store node else node)
      | _, _ => none
    | none => none

private def limbsParamAdapters (enums : List Aiur.Generic.EnumDecl) (ty : Lower.Ty) : List Fn :=
  match findDataLimbListDesc enums ty with
  | some d => [dataLimbListToKlimbsFn d]
  | none => []

private def limbsResultAdapters (enums : List Aiur.Generic.EnumDecl) (ty : Lower.Ty) : List Fn :=
  match findDataLimbListDesc enums ty with
  | some d => [klimbsToDataLimbListFn d]
  | none => []

private def streamParamAdapters (enums : List Aiur.Generic.EnumDecl) (ty : Lower.Ty) : List Fn :=
  match findDataByteListSpec enums ty with
  | some s => dataByteListToStreamFnsOf s
  | none => []

private def streamResultAdapters (enums : List Aiur.Generic.EnumDecl) (ty : Lower.Ty) : List Fn :=
  match findDataByteListSpec enums ty with
  | some s => streamToDataByteListFnsOf s
  | none => []

private def intParamAdapters (enums : List Aiur.Generic.EnumDecl) (ty : Lower.Ty) : List Fn :=
  match findProd2Desc enums ty with
  | some pd => limbsParamAdapters enums pd.sndTy
  | none => []

private def intResultAdapters (enums : List Aiur.Generic.EnumDecl) (ty : Lower.Ty) : List Fn :=
  match findProd2Desc enums ty with
  | some pd => limbsResultAdapters enums pd.sndTy
  | none => []

/-- Binding of a lowered `Prog` function `fnName` to a verified `KernelPrimOp`. -/
structure KernelPrimBinding where
  fnName : String
  op : KernelPrimOp
  canInline : Bool := true
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Configuration for `lowerKernelPrimOps` and `lowerKernelPrimProgram`. -/
structure KernelPrimConfig where
  bindings : List KernelPrimBinding := []
  enums : List Aiur.Generic.EnumDecl := []
  enableNat : Bool := true
  enableInt : Bool := true
  enableBitVec : Bool := true
  enableStr : Bool := true
  inlineOps : Bool := true
  pruneRoots : Option (List String) := none
  deriving BEq, Repr, Inhabited

/-- Whether `op` is enabled under `cfg`. -/
def kernelPrimOpEnabled (cfg : KernelPrimConfig) (op : KernelPrimOp) : Bool :=
  match op.family with
  | .nat => cfg.enableNat
  | .int => cfg.enableInt
  | .bitvec => cfg.enableBitVec
  | .str => cfg.enableStr

/-- Direct inline Formal Aiur expression for a canonical-ABI `KernelPrimOp`. -/
def kernelPrimOpExpr (op : KernelPrimOp) (xs : List Expr) : Option Expr :=
  if xs.length == op.arity then some (callE op.qualifiedCall xs) else none

/-- Direct scalar `Field` (`< 2^56`) body for the 16 non-pair `Nat` ops. -/
def kernelPrimScalarNatBody (op : KernelPrimOp) (paramNames : List String) : Option Expr :=
  if op.isScalarNatOp && paramNames.length == op.arity then
    let callRaw := callE op.qualifiedCall
      (paramNames.map fun nm => callE "KernelPrim::klimbs_of_field" [vE nm])
    if op.isScalarBoolNatOp then some callRaw
    else some (callE "KernelPrim::klimbs_to_field" [callRaw])
  else none

/-- Enum-adapted `TypedRep` body synthesis (used when `enums ≠ []`). -/
def kernelPrimAdaptedBody (enums : List Aiur.Generic.EnumDecl) (op : KernelPrimOp)
    (params : List (String × Lower.Ty)) (resultTy : Lower.Ty) : Option Expr :=
  match op, params with
  | .natSucc, [pa] | .natPred, [pa] =>
    match unwrapLimbsParam enums pa with
    | some (aE, wA) =>
      (wrapLimbsResult enums resultTy (callE op.qualifiedCall [aE])).map wA
    | none => none
  | .natAdd, [pa, pb] | .natSub, [pa, pb] | .natMul, [pa, pb]
  | .natDiv, [pa, pb] | .natMod, [pa, pb] | .natPow, [pa, pb]
  | .natGcd, [pa, pb] | .natLand, [pa, pb] | .natLor, [pa, pb]
  | .natXor, [pa, pb] | .natShl, [pa, pb] | .natShr, [pa, pb]
  | .bitvecToNat, [pa, pb] =>
    match unwrapLimbsParam enums pa, unwrapLimbsParam enums pb with
    | some (aE, wA), some (bE, wB) =>
      (wrapLimbsResult enums resultTy (callE op.qualifiedCall [aE, bE])).map
        fun out => wA (wB out)
    | _, _ => none
  | .natBeq, [pa, pb] | .natBle, [pa, pb] | .natBlt, [pa, pb] =>
    match unwrapLimbsParam enums pa, unwrapLimbsParam enums pb with
    | some (aE, wA), some (bE, wB) =>
      (wrapBoolResult enums resultTy (callE op.qualifiedCall [aE, bE])).map
        fun out => wA (wB out)
    | _, _ => none
  | .natDivMod, [pa, pb] =>
    match unwrapLimbsParam enums pa, unwrapLimbsParam enums pb with
    | some (aE, wA), some (bE, wB) =>
      let raw := callE op.qualifiedCall [aE, bE]
      match resultTy with
      | .tuple [tq, tr] =>
        match wrapLimbsResult enums tq (vE "_kp_q"), wrapLimbsResult enums tr (vE "_kp_r") with
        | some qOut, some rOut =>
          some (wA (wB (.letValue (.tuple [.bind "_kp_q", .bind "_kp_r"]) raw (.tuple [qOut, rOut]))))
        | _, _ => none
      | _ =>
        match findProd2Desc enums resultTy with
        | some pd =>
          match wrapLimbsResult enums pd.fstTy (vE "_kp_q"),
                wrapLimbsResult enums pd.sndTy (vE "_kp_r") with
          | some qOut, some rOut =>
            let node : Expr := .construct pd.enumName (some []) pd.mkCtor [qOut, rOut]
            some (wA (wB (.letValue (.tuple [.bind "_kp_q", .bind "_kp_r"]) raw
              (if pd.boxed then .store node else node))))
          | _, _ => none
        | none => none
    | _, _ => none
  | .bitvecUlt, [pw, pl, pr] =>
    match unwrapLimbsParam enums pw, unwrapLimbsParam enums pl, unwrapLimbsParam enums pr with
    | some (wE, wW), some (lE, wL), some (rE, wR) =>
      (wrapBoolResult enums resultTy (callE op.qualifiedCall [wE, lE, rE])).map
        fun out => wW (wL (wR out))
    | _, _, _ => none
  | .intNeg, [pa] =>
    match unwrapIntParam enums pa with
    | some (aE, wA) =>
      (wrapIntResult enums resultTy (callE op.qualifiedCall [aE])).map wA
    | none => none
  | .intNatAbs, [pa] =>
    match unwrapIntParam enums pa with
    | some (aE, wA) =>
      (wrapLimbsResult enums resultTy (callE op.qualifiedCall [aE])).map wA
    | none => none
  | .intAdd, [pa, pb] | .intSub, [pa, pb] | .intMul, [pa, pb]
  | .intEdiv, [pa, pb] | .intEmod, [pa, pb] =>
    match unwrapIntParam enums pa, unwrapIntParam enums pb with
    | some (aE, wA), some (bE, wB) =>
      (wrapIntResult enums resultTy (callE op.qualifiedCall [aE, bE])).map
        fun out => wA (wB out)
    | _, _ => none
  | .intBdiv, [pa, pm] | .intBmod, [pa, pm] | .intPow, [pa, pm] =>
    match unwrapIntParam enums pa, unwrapLimbsParam enums pm with
    | some (aE, wA), some (mE, wM) =>
      (wrapIntResult enums resultTy (callE op.qualifiedCall [aE, mE])).map
        fun out => wA (wM out)
    | _, _ => none
  | .strEq, [pa, pb] =>
    match unwrapStreamParam enums pa, unwrapStreamParam enums pb with
    | some aE, some bE => wrapBoolResult enums resultTy (callE op.qualifiedCall [aE, bE])
    | _, _ => none
  | .strAppend, [pa, pb] =>
    match unwrapStreamParam enums pa, unwrapStreamParam enums pb with
    | some aE, some bE => wrapStreamResult enums resultTy (callE op.qualifiedCall [aE, bE])
    | _, _ => none
  | .strByteSize, [pa] | .strLastChar, [pa] =>
    match unwrapStreamParam enums pa with
    | some aE =>
      if resultTy == .field then some (callE op.qualifiedCall [aE])
      else if resultTy == u32Ty then
        some (callE "UInt32::from_field" [callE op.qualifiedCall [aE]])
      else if resultTy == u64Ty then
        some (callE "UInt64::from_field" [callE op.qualifiedCall [aE]])
      else if resultTy == limbsTy then
        some (callE "KernelPrim::klimbs_of_field" [callE op.qualifiedCall [aE]])
      else if resultTy == Lower.objTy then some (Lower.natE (callE op.qualifiedCall [aE]))
      else none
    | none => none
  | .strUtf8Valid, [pa] =>
    match unwrapStreamParam enums pa with
    | some aE => if resultTy == .tuple [] then some (callE op.qualifiedCall [aE]) else none
    | none => none
  | .strUtf8Encode, [(cp, cpTy), pt] =>
    match unwrapStreamParam enums pt with
    | some tE =>
      if cpTy == .field then
        wrapStreamResult enums resultTy (callE op.qualifiedCall [vE cp, tE])
      else if cpTy == u32Ty then
        wrapStreamResult enums resultTy
          (callE op.qualifiedCall
            [callE "UInt32::compact_field" [callE "UInt32::compact" [vE cp]], tE])
      else if cpTy == u64Ty then
        wrapStreamResult enums resultTy
          (callE op.qualifiedCall [callE "UInt64::to_field" [vE cp], tE])
      else if cpTy == limbsTy then
        wrapStreamResult enums resultTy
          (callE op.qualifiedCall [callE "KernelPrim::klimbs_to_field" [vE cp], tE])
      else if cpTy == Lower.objTy then
        let raw := "_kp_cp_" ++ cp
        if objHasBN enums then
          let bnv := "_kp_cp_bn_" ++ cp
          let cpExpr := matchE (vE cp)
            [ (Lower.pN (.bind raw), vE raw)
            , (Lower.pC "BN" [.bind bnv], callE "KernelPrim::klimbs_to_field" [vE bnv]) ]
          wrapStreamResult enums resultTy (callE op.qualifiedCall [cpExpr, tE])
        else
          (wrapStreamResult enums resultTy (callE op.qualifiedCall [vE raw, tE])).map
            fun out => .letValue (Lower.pN (.bind raw)) (vE cp) out
      else none
    | none => none
  | _, _ => none

/-- Unified function-body lowering for a `KernelPrimOp`:
1. Direct canonical `KernelPrim` ABI (`params.map Prod.snd == op.canonicalParamTys` and
   `resultTy == op.canonicalResultTy`),
2. Direct scalar `Field` (`< 2^56`) `Nat` ABI (`op.isScalarNatOp`, all `.field` params/result),
3. Full `TypedRep` enum/struct-adapted ABI when `!enums.isEmpty`. -/
def kernelPrimOpBody (op : KernelPrimOp) (params : List (String × Lower.Ty))
    (resultTy : Lower.Ty) (enums : List Aiur.Generic.EnumDecl := []) : Option Expr :=
  if params.map Prod.snd == op.canonicalParamTys && resultTy == op.canonicalResultTy then
    some (callE op.qualifiedCall (params.map fun p => vE p.1))
  else if op.isScalarNatOp && params.length == op.arity &&
      params.all (fun p => p.2 == .field) && resultTy == .field then
    kernelPrimScalarNatBody op (params.map Prod.fst)
  else if !enums.isEmpty then
    kernelPrimAdaptedBody enums op params resultTy
  else none

/-- Local call-site rewriter for bound `KernelPrimOp`s:
only inlines canonical-ABI bindings with `canInline = true` directly at call sites;
scalar-adapted and enum-adapted wrappers keep their body rewritten as shared chips. -/
def lowerKernelPrimCall (bindings : List KernelPrimBinding) (inlineOps : Bool)
    (nm : String) (targs : Option (List Lower.Ty)) (xs' : List Expr) : Expr :=
  if inlineOps && targs == some [] then
    match bindings.find? (·.fnName == nm) with
    | some b =>
      if !b.canInline then .call nm targs xs'
      else (kernelPrimOpExpr b.op xs').getD (.call nm targs xs')
    | none => .call nm targs xs'
  else .call nm targs xs'

mutual

/-- Strictly structural bottom-up `KernelPrim` intrinsic expression rewriter. -/
def lowerKernelPrimExpr (bindings : List KernelPrimBinding) (inlineOps : Bool) : Expr → Expr
  | .call nm targs xs =>
    lowerKernelPrimCall bindings inlineOps nm targs (lowerKernelPrimExprList bindings inlineOps xs)
  | .tuple xs => .tuple (lowerKernelPrimExprList bindings inlineOps xs)
  | .array xs => .array (lowerKernelPrimExprList bindings inlineOps xs)
  | .construct ty targs nm xs =>
    .construct ty targs nm (lowerKernelPrimExprList bindings inlineOps xs)
  | .constructAs ty targs nm xs =>
    .constructAs ty targs nm (lowerKernelPrimExprList bindings inlineOps xs)
  | .record ty fs => .record ty (lowerKernelPrimExprList bindings inlineOps fs)
  | .update ty fs => .update ty (lowerKernelPrimExprList bindings inlineOps fs)
  | .builtin op xs => .builtin op (lowerKernelPrimExprList bindings inlineOps xs)
  | .repeat x n => .repeat (lowerKernelPrimExpr bindings inlineOps x) n
  | .index x i => .index (lowerKernelPrimExpr bindings inlineOps x) i
  | .slice x a b => .slice (lowerKernelPrimExpr bindings inlineOps x) a b
  | .member x f => .member (lowerKernelPrimExpr bindings inlineOps x) f
  | .project x i => .project (lowerKernelPrimExpr bindings inlineOps x) i
  | .store x => .store (lowerKernelPrimExpr bindings inlineOps x)
  | .load x => .load (lowerKernelPrimExpr bindings inlineOps x)
  | .hint ty x ch => .hint ty (lowerKernelPrimExpr bindings inlineOps x) ch
  | .neg x => .neg (lowerKernelPrimExpr bindings inlineOps x)
  | .binary op x y =>
    .binary op (lowerKernelPrimExpr bindings inlineOps x)
      (lowerKernelPrimExpr bindings inlineOps y)
  | .letValue p x b =>
    .letValue p (lowerKernelPrimExpr bindings inlineOps x)
      (lowerKernelPrimExpr bindings inlineOps b)
  | .matchValue s arms =>
    .matchValue (lowerKernelPrimExpr bindings inlineOps s)
      (lowerKernelPrimArms bindings inlineOps arms)
  | .literal n => .literal n
  | .var x => .var x
  | .global nm targs => .global nm targs
  | .control c e => .control c e

def lowerKernelPrimExprList (bindings : List KernelPrimBinding) (inlineOps : Bool) :
    List Expr → List Expr
  | [] => []
  | x :: xs =>
    lowerKernelPrimExpr bindings inlineOps x :: lowerKernelPrimExprList bindings inlineOps xs

def lowerKernelPrimArms (bindings : List KernelPrimBinding) (inlineOps : Bool) :
    List (Pat × Expr) → List (Pat × Expr)
  | [] => []
  | (p, b) :: rest =>
    (p, lowerKernelPrimExpr bindings inlineOps b) :: lowerKernelPrimArms bindings inlineOps rest

end

/-- Lower a single `Lower.Fn` under `bindings`. -/
def lowerKernelPrimFn (bindings : List KernelPrimBinding) (inlineOps : Bool) (f : Fn)
    (enums : List Aiur.Generic.EnumDecl := []) : Fn :=
  match bindings.find? (·.fnName == f.name) with
  | some b =>
    if f.typeParams.isEmpty then
      match kernelPrimOpBody b.op f.params f.result enums with
      | some body' => { f with body := body', isInline := b.canInline }
      | none => { f with body := lowerKernelPrimExpr bindings inlineOps f.body }
    else
      { f with body := lowerKernelPrimExpr bindings inlineOps f.body }
  | none =>
    { f with body := lowerKernelPrimExpr bindings inlineOps f.body }

/-- Adapter helper functions demanded by a single bound `KernelPrim` function against `enums`. -/
def adaptersForKernelPrimFn (enums : List Aiur.Generic.EnumDecl) (b : KernelPrimBinding)
    (f : Fn) : List Fn :=
  if enums.isEmpty || !f.typeParams.isEmpty then []
  else if f.params.map Prod.snd == b.op.canonicalParamTys && f.result == b.op.canonicalResultTy then []
  else if b.op.isScalarNatOp && f.params.length == b.op.arity &&
      f.params.all (fun p => p.2 == .field) && f.result == .field then []
  else
    match b.op, f.params with
    | .natSucc, [(_, ta)] | .natPred, [(_, ta)] =>
      limbsParamAdapters enums ta ++ limbsResultAdapters enums f.result
    | .natAdd, [(_, ta), (_, tb)] | .natSub, [(_, ta), (_, tb)] | .natMul, [(_, ta), (_, tb)]
    | .natDiv, [(_, ta), (_, tb)] | .natMod, [(_, ta), (_, tb)] | .natPow, [(_, ta), (_, tb)]
    | .natGcd, [(_, ta), (_, tb)] | .natLand, [(_, ta), (_, tb)] | .natLor, [(_, ta), (_, tb)]
    | .natXor, [(_, ta), (_, tb)] | .natShl, [(_, ta), (_, tb)] | .natShr, [(_, ta), (_, tb)]
    | .bitvecToNat, [(_, ta), (_, tb)] =>
      limbsParamAdapters enums ta ++ limbsParamAdapters enums tb ++ limbsResultAdapters enums f.result
    | .natBeq, [(_, ta), (_, tb)] | .natBle, [(_, ta), (_, tb)] | .natBlt, [(_, ta), (_, tb)] =>
      limbsParamAdapters enums ta ++ limbsParamAdapters enums tb
    | .natDivMod, [(_, ta), (_, tb)] =>
      let resAdap := match f.result with
        | .tuple [tq, tr] => limbsResultAdapters enums tq ++ limbsResultAdapters enums tr
        | _ => match findProd2Desc enums f.result with
          | some pd => limbsResultAdapters enums pd.fstTy ++ limbsResultAdapters enums pd.sndTy
          | none => []
      limbsParamAdapters enums ta ++ limbsParamAdapters enums tb ++ resAdap
    | .bitvecUlt, [(_, tw), (_, tl), (_, tr)] =>
      limbsParamAdapters enums tw ++ limbsParamAdapters enums tl ++ limbsParamAdapters enums tr
    | .intNeg, [(_, ta)] =>
      intParamAdapters enums ta ++ intResultAdapters enums f.result
    | .intNatAbs, [(_, ta)] =>
      intParamAdapters enums ta ++ limbsResultAdapters enums f.result
    | .intAdd, [(_, ta), (_, tb)] | .intSub, [(_, ta), (_, tb)] | .intMul, [(_, ta), (_, tb)]
    | .intEdiv, [(_, ta), (_, tb)] | .intEmod, [(_, ta), (_, tb)] =>
      intParamAdapters enums ta ++ intParamAdapters enums tb ++ intResultAdapters enums f.result
    | .intBdiv, [(_, ta), (_, tm)] | .intBmod, [(_, ta), (_, tm)] | .intPow, [(_, ta), (_, tm)] =>
      intParamAdapters enums ta ++ limbsParamAdapters enums tm ++ intResultAdapters enums f.result
    | .strEq, [(_, ta), (_, tb)] =>
      streamParamAdapters enums ta ++ streamParamAdapters enums tb
    | .strAppend, [(_, ta), (_, tb)] =>
      streamParamAdapters enums ta ++ streamParamAdapters enums tb ++ streamResultAdapters enums f.result
    | .strByteSize, [(_, ta)] | .strLastChar, [(_, ta)] | .strUtf8Valid, [(_, ta)] =>
      streamParamAdapters enums ta
    | .strUtf8Encode, [_, (_, tt)] =>
      streamParamAdapters enums tt ++ streamResultAdapters enums f.result
    | _, _ => []

private def dedupFnsByName (seen : List String) : List Fn → List Fn
  | [] => []
  | f :: rest =>
    if seen.contains f.name then dedupFnsByName seen rest
    else f :: dedupFnsByName (f.name :: seen) rest

/-- Deduplicated `Prog` adapter helper functions demanded by `active` bindings over `fns`. -/
def demandedKernelPrimAdapters (enums : List Aiur.Generic.EnumDecl)
    (active : List KernelPrimBinding) (fns : List Fn) : List Fn :=
  let raw := fns.flatMap fun f =>
    match active.find? (·.fnName == f.name) with
    | some b => adaptersForKernelPrimFn enums b f
    | none => []
  dedupFnsByName (fns.map (·.name)) raw

/-- Active bindings enabled by `cfg : KernelPrimConfig`. -/
def activeKernelPrimBindings (cfg : KernelPrimConfig) : List KernelPrimBinding :=
  cfg.bindings.filter (fun b => kernelPrimOpEnabled cfg b.op)

/-- Core `KernelPrim` intrinsic lowering pass on a list of `Lower.Fn`s (before pruning). -/
def lowerKernelPrimOpsCore (cfg : KernelPrimConfig) (fns : List Fn) : List Fn :=
  let active := activeKernelPrimBindings cfg
  if active.isEmpty then fns
  else
    let adapters := demandedKernelPrimAdapters cfg.enums active fns
    fns.map (fun f => lowerKernelPrimFn active cfg.inlineOps f cfg.enums) ++ adapters

/-- Full `KernelPrim` intrinsic lowering pass (with optional `pruneUnreachable`). -/
def lowerKernelPrimOps (cfg : KernelPrimConfig) (fns : List Fn) : List Fn :=
  let lowered := lowerKernelPrimOpsCore cfg fns
  match cfg.pruneRoots with
  | some roots => pruneUnreachable roots lowered
  | none => lowered

/-- Apply `lowerKernelPrimOps` to a `TypedLower.LoweredProgram` and recompute its minimal `TableTier`. -/
def lowerKernelPrimProgram (cfg : KernelPrimConfig) (lp : LoweredProgram) : LoweredProgram :=
  let cfg' := if cfg.enums.isEmpty then { cfg with enums := lp.program.enums } else cfg
  let fns' := lowerKernelPrimOps cfg' lp.program.functions
  let tier' := FieldLower.computeTier fns'
  { lp with
    program := { lp.program with functions := fns' }
    tier := tier' }

private def gkeySourceCId? : IxCC.Key.GKey → Option IxCC.Src.CId
  | .const c _ | .byName c _ => some c
  | .spec g _ | .worker g _ | .entry g _ => gkeySourceCId? g
  | .recStar _ _ | .wrapper _ _ | .lam _ _ | .dispatch _ => none

private def funAddress? (src : IxCC.Src.Program) (fd : IxCC.Fir.Fun) :
    Option IxCC.Ixon.Address :=
  (gkeySourceCId? fd.key).bind fun cid => (src.entry? cid).map (·.addr)

/-- Resolve all `@[circuit_intrinsic "ixvm.prim.*"]` directives from a resolved
`Schedule.CircuitSchedule` into concrete `KernelPrimBinding`s against `fns` and `enums`.
Only canonical-ABI functions are marked `canInline := true`; scalar-Field and enum-adapted
wrappers stay shared chips (`canInline := false`). -/
def resolveKernelPrimBindings (src : IxCC.Src.Program) (P : IxCC.Fir.Program)
    (resolvedSched : Schedule.CircuitSchedule) (fns : List Fn)
    (enums : List Aiur.Generic.EnumDecl := []) : List KernelPrimBinding :=
  P.funList.filterMap fun (fid, fd) => do
    let fs := resolvedSched.forFun fid (funAddress? src fd)
    let intrName ← fs.intrinsic
    let op ← KernelPrimOp.ofIntrinsicName? intrName
    let nm := funName fid
    let fnDef ← fns.find? (·.name == nm)
    if !fnDef.typeParams.isEmpty then none
    else if (kernelPrimOpBody op fnDef.params fnDef.result enums).isSome then
      let isCanonical :=
        fnDef.params.map Prod.snd == op.canonicalParamTys && fnDef.result == op.canonicalResultTy
      some { fnName := nm, op, canInline := isCanonical }
    else none

private def isStreamOrObjTy (enums : List Aiur.Generic.EnumDecl) (ty : Lower.Ty) : Bool :=
  ty == byteStreamTy || ty == Lower.objTy || (findDataByteListSpec enums ty).isSome

private def isNatScalarOrObjTy (ty : Lower.Ty) : Bool :=
  ty == .field || ty == u32Ty || ty == u64Ty || ty == limbsTy || ty == Lower.objTy

/-- Check whether `op` has a valid `Obj`-backed `List UInt8` lowered signature (with at least
one `Obj` stream parameter or result), permitting pure-Lean source fallback in
`validateKernelPrimBindings` while keeping monomorphic `Bytes::Stream` / `DataByteList`
signatures fail-closed under `kernelPrimOpBody`. -/
private def strObjSourceLayout (op : KernelPrimOp) (enums : List Aiur.Generic.EnumDecl)
    (params : List Lower.Ty) (result : Lower.Ty) : Bool :=
  let okBool (ty : Lower.Ty) : Bool :=
    ty == .field || ty == Lower.objTy || (findBoolEnumDesc enums ty).isSome
  match op, params with
  | .strEq, [ta, tb] =>
    (ta == Lower.objTy || tb == Lower.objTy) &&
      isStreamOrObjTy enums ta && isStreamOrObjTy enums tb && okBool result
  | .strAppend, [ta, tb] =>
    (ta == Lower.objTy || tb == Lower.objTy || result == Lower.objTy) &&
      isStreamOrObjTy enums ta && isStreamOrObjTy enums tb && isStreamOrObjTy enums result
  | .strByteSize, [ta] | .strLastChar, [ta] =>
    ta == Lower.objTy && isNatScalarOrObjTy result
  | .strUtf8Valid, [ta] =>
    ta == Lower.objTy && result == .tuple []
  | .strUtf8Encode, [tcp, tt] =>
    (tt == Lower.objTy || result == Lower.objTy) &&
      isNatScalarOrObjTy tcp && isStreamOrObjTy enums tt && isStreamOrObjTy enums result
  | _, _ => false

/-- Certified pure-Lean source fallback for `ixvm.prim.str_*` when `PolyShapeInfer` leaves
`List UInt8` as `Prog::Obj`: retains the lowered pure-Lean `Ix.Kernel.primBytes*` /
`primUtf8*` definition verbatim (verified directly by `TypedLower` / `BigNatWholeProof`).
Strictly rejects `.trap` bodies, non-safe/non-`defn` declarations, and non-`Obj`-stream
signatures fail-closed. -/
private def keepStrObjSource (src : IxCC.Src.Program) (fd : IxCC.Fir.Fun) (op : KernelPrimOp)
    (fnDef : Fn) (enums : List Aiur.Generic.EnumDecl) : Bool :=
  if fd.body matches .trap then false
  else
    match gkeySourceCId? fd.key with
    | none => false
    | some cid =>
      match src.decl? cid with
      | some (.defn .defn .safe _ _ _) =>
        strObjSourceLayout op enums (fnDef.params.map Prod.snd) fnDef.result
      | _ => false

/-- Fail-closed validation: verify every reachable function carrying an enabled
`@[circuit_intrinsic "ixvm.prim.*"]` directive matched `kernelPrimOpBody` (or qualifies for
the certified pure-Lean `Obj`-stream source fallback `keepStrObjSource`). -/
def validateKernelPrimBindings (src : IxCC.Src.Program) (P : IxCC.Fir.Program)
    (resolvedSched : Schedule.CircuitSchedule) (fns : List Fn)
    (enums : List Aiur.Generic.EnumDecl)
    (enableNat enableInt enableBitVec enableStr : Bool := true) : Except String Unit := do
  for (fid, fd) in P.funList do
    let fs := resolvedSched.forFun fid (funAddress? src fd)
    if let some intrName := fs.intrinsic then
      if let some op := KernelPrimOp.ofIntrinsicName? intrName then
        let enabled := match op.family with
          | .nat => enableNat
          | .int => enableInt
          | .bitvec => enableBitVec
          | .str => enableStr
        if enabled then
          let nm := funName fid
          match fns.find? (·.name == nm) with
          | none =>
            throw s!"kernel primitive intrinsic '{intrName}' on {nm}: lowered function missing"
          | some fnDef =>
            if !fnDef.typeParams.isEmpty ||
                ((kernelPrimOpBody op fnDef.params fnDef.result enums).isNone &&
                 !keepStrObjSource src fd op fnDef enums) then
              throw s!"kernel primitive intrinsic '{intrName}' on {nm} failed signature match: \
                params={reprStr fnDef.params}, result={reprStr fnDef.result}"


end IxCC.AiurBackend.KernelPrimLink

namespace IxCC.AiurBackend.BytesPrimLink

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.AiurBackend.Lower
  (Expr Pat Fn natLimit moduleName qualified qualifyName qualifyPat qualifyExpr
   qualifyPatF qualifyExprF hasDoubleColon allDistinct allDistinct_iff_nodup
   isPlainExpr isPlainList isPlainArms isPlainExpr_qualifyExprF
   vE litE letE matchE callE addE funName entryName)
open IxCC.AiurBackend.TypedRep (Rep)
open IxCC.AiurBackend.TypedLower (LoweredProgram)
open IxCC.AiurBackend.InlineFuse (pruneUnreachable)
open IxCC.AiurBackend.WitnessIO (u8Ty byteStreamTy)
open IxCC.AiurBackend.CompressionIntrinsics
  (AliasSpec LinkConfig
   usesGoldilocksLibrary usesBlake3Library usesStarkIOLibrary usesKzgIOLibrary
   usesIxvmIOLibrary checkCompressionWorld)
open IxCC.AiurBackend.BytesPrimSpec
  (u64Ty addressRefTy digestWordsTy bytesPrimModule checkU8BitDecompTable
   checkBytesPrimFunctions checkBytesPrimWorld
   words8ToDigest64 words32ToBlock128 digest64LoWords digest64HiWords)

/-! ## Section 1: Verified Bytes / Fixed-Width BLAKE3 Primitive Taxonomy (`BytesPrimOp`) -/

/-- Family classification for demand-gating `BytesPrim` intrinsic lowering. -/
inductive BytesPrimFamily where
  | bytes
  | blake3Fixed
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Verified primitive operations backed by `BytesPrimSpec.bytesPrimModule`. -/
inductive BytesPrimOp where
  | addrEq
  | digestWordsEq
  | byteCrumbs4
  | digestToAddr
  | addrToDigest
  | digestToStream
  | prependDigest
  | addrToStream
  | bytesEq8
  | u64ToLe
  | u64FromLe
  | u64ToStream
  | u64FromStream
  | blake3HashLeaf33
  | blake3HashNode65
  | blake3HashProj
  | b2m16Compress64
  | pack16Mod
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Parse `@[circuit_intrinsic "ixvm.bytes.*"]` / `"blake3.hash_*"` / `"b2m16.*"` into a `BytesPrimOp`. -/
def BytesPrimOp.ofIntrinsicName? : String → Option BytesPrimOp
  | "ixvm.bytes.addr_eq" => some .addrEq
  | "ixvm.bytes.digest_words_eq" => some .digestWordsEq
  | "ixvm.bytes.byte_crumbs4" => some .byteCrumbs4
  | "ixvm.bytes.digest_to_addr" => some .digestToAddr
  | "ixvm.bytes.addr_to_digest" => some .addrToDigest
  | "ixvm.bytes.digest_to_stream" => some .digestToStream
  | "ixvm.bytes.prepend_digest" => some .prependDigest
  | "ixvm.bytes.addr_to_stream" => some .addrToStream
  | "ixvm.bytes.bytes_eq_8" => some .bytesEq8
  | "ixvm.bytes.u64_to_le" => some .u64ToLe
  | "ixvm.bytes.u64_from_le" => some .u64FromLe
  | "ixvm.bytes.u64_to_stream" => some .u64ToStream
  | "ixvm.bytes.u64_from_stream" => some .u64FromStream
  | "blake3.hash_leaf33" => some .blake3HashLeaf33
  | "blake3.hash_node65" => some .blake3HashNode65
  | "blake3.hash_proj" => some .blake3HashProj
  | "b2m16.compress64" => some .b2m16Compress64
  | "ixvm.bytes.pack16_mod" => some .pack16Mod
  | _ => none

/-- Canonical intrinsic directive name for a `BytesPrimOp`. -/
def BytesPrimOp.intrinsicName : BytesPrimOp → String
  | .addrEq => "ixvm.bytes.addr_eq"
  | .digestWordsEq => "ixvm.bytes.digest_words_eq"
  | .byteCrumbs4 => "ixvm.bytes.byte_crumbs4"
  | .digestToAddr => "ixvm.bytes.digest_to_addr"
  | .addrToDigest => "ixvm.bytes.addr_to_digest"
  | .digestToStream => "ixvm.bytes.digest_to_stream"
  | .prependDigest => "ixvm.bytes.prepend_digest"
  | .addrToStream => "ixvm.bytes.addr_to_stream"
  | .bytesEq8 => "ixvm.bytes.bytes_eq_8"
  | .u64ToLe => "ixvm.bytes.u64_to_le"
  | .u64FromLe => "ixvm.bytes.u64_from_le"
  | .u64ToStream => "ixvm.bytes.u64_to_stream"
  | .u64FromStream => "ixvm.bytes.u64_from_stream"
  | .blake3HashLeaf33 => "blake3.hash_leaf33"
  | .blake3HashNode65 => "blake3.hash_node65"
  | .blake3HashProj => "blake3.hash_proj"
  | .b2m16Compress64 => "b2m16.compress64"
  | .pack16Mod => "ixvm.bytes.pack16_mod"

/-- Family of a `BytesPrimOp`. -/
def BytesPrimOp.family : BytesPrimOp → BytesPrimFamily
  | .blake3HashLeaf33 | .blake3HashNode65 | .blake3HashProj => .blake3Fixed
  | _ => .bytes

/-- Qualified Formal Aiur function name in `BytesPrim` for each `BytesPrimOp`. -/
def BytesPrimOp.qualifiedCall : BytesPrimOp → String
  | .addrEq => "BytesPrim::addr_eq"
  | .digestWordsEq => "BytesPrim::digest_words_eq"
  | .byteCrumbs4 => "BytesPrim::byte_crumbs4"
  | .digestToAddr => "BytesPrim::digest_to_addr"
  | .addrToDigest => "BytesPrim::addr_to_digest"
  | .digestToStream => "BytesPrim::digest_to_stream"
  | .prependDigest => "BytesPrim::prepend_digest"
  | .addrToStream => "BytesPrim::addr_to_stream"
  | .bytesEq8 => "BytesPrim::bytes_eq_8"
  | .u64ToLe => "BytesPrim::u64_to_le"
  | .u64FromLe => "BytesPrim::u64_from_le"
  | .u64ToStream => "BytesPrim::u64_to_stream"
  | .u64FromStream => "BytesPrim::u64_from_stream"
  | .blake3HashLeaf33 => "BytesPrim::blake3_hash_leaf33"
  | .blake3HashNode65 => "BytesPrim::blake3_hash_node65"
  | .blake3HashProj => "BytesPrim::blake3_hash_proj"
  | .b2m16Compress64 => "BytesPrim::b2m16_compress64"
  | .pack16Mod => "BytesPrim::pack_16bytes_mod"

/-- Canonical Formal Aiur parameter types for each `BytesPrimOp`. -/
def BytesPrimOp.canonicalParamTys : BytesPrimOp → List Lower.Ty
  | .addrEq => [addressRefTy, addressRefTy]
  | .digestWordsEq => [digestWordsTy, digestWordsTy]
  | .byteCrumbs4 => [.field]
  | .digestToAddr => [digestWordsTy]
  | .addrToDigest => [addressRefTy]
  | .digestToStream => [digestWordsTy]
  | .prependDigest => [digestWordsTy, byteStreamTy]
  | .addrToStream => [addressRefTy]
  | .bytesEq8 => [byteStreamTy, byteStreamTy]
  | .u64ToLe => [.field]
  | .u64FromLe => [u64Ty]
  | .u64ToStream => [.field, byteStreamTy]
  | .u64FromStream => [byteStreamTy]
  | .blake3HashLeaf33 => [digestWordsTy]
  | .blake3HashNode65 => [digestWordsTy, digestWordsTy]
  | .blake3HashProj => [.field, .field, .field, .field, digestWordsTy]
  | .b2m16Compress64 =>
    [digestWordsTy, digestWordsTy, digestWordsTy, digestWordsTy, digestWordsTy, digestWordsTy,
     .field, .field, .field]
  | .pack16Mod => List.replicate 16 .field

/-- Canonical Formal Aiur result type for each `BytesPrimOp`. -/
def BytesPrimOp.canonicalResultTy : BytesPrimOp → Lower.Ty
  | .addrEq => .field
  | .digestWordsEq => .field
  | .byteCrumbs4 => .tuple [.field, .field, .field, .field]
  | .digestToAddr => addressRefTy
  | .addrToDigest => digestWordsTy
  | .digestToStream => byteStreamTy
  | .prependDigest => byteStreamTy
  | .addrToStream => byteStreamTy
  | .bytesEq8 => .field
  | .u64ToLe => u64Ty
  | .u64FromLe => .field
  | .u64ToStream => byteStreamTy
  | .u64FromStream => .tuple [.field, .field, byteStreamTy]
  | .blake3HashLeaf33 => digestWordsTy
  | .blake3HashNode65 => digestWordsTy
  | .blake3HashProj => digestWordsTy
  | .b2m16Compress64 => .tuple [digestWordsTy, digestWordsTy]
  | .pack16Mod => .tuple [.field, .field, .field, .field]

/-- Stream-overload target chips permitted for `op` when `enums = []`. -/
def BytesPrimOp.allowsAlt : BytesPrimOp → BytesPrimOp → Bool
  | .addrEq, .bytesEq8 => true
  | .u64ToLe, .u64ToStream => true
  | .u64FromLe, .u64FromStream => true
  | _, _ => false

/-- Canonical arity of a `BytesPrimOp`. -/
def BytesPrimOp.arity (op : BytesPrimOp) : Nat :=
  op.canonicalParamTys.length

theorem BytesPrimOp.ofIntrinsicName?_intrinsicName (op : BytesPrimOp) :
    BytesPrimOp.ofIntrinsicName? op.intrinsicName = some op := by
  cases op <;> rfl

theorem BytesPrimOp.canonicalParamTys_length (op : BytesPrimOp) :
    op.canonicalParamTys.length = op.arity := rfl

theorem qualifyName_bytesPrimOp (op : BytesPrimOp) :
    qualifyName op.qualifiedCall = op.qualifiedCall := by
  cases op <;> rfl

/-! ## Section 2: Monomorphic `TypedRep` Descriptors & Fail-Closed Lowering Pass -/

/-- True iff `ty` is `Prog::Obj` / `Obj` (or pointer thereto) — NEVER accepted by `BytesPrimLink`. -/
def isObjTy : Lower.Ty → Bool
  | .named nm _ => nm == "Obj" || nm == "Prog::Obj"
  | .ptr t => isObjTy t
  | _ => false

/-- Lowered `Prog` enum descriptor for an 8-`Field` 1-ctor `DigestWords` struct. -/
structure DigestWordsDesc where
  enumName : String
  ctorName : String
  boxed : Bool
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Detect whether `ty` is a monomorphic 1-ctor 8-`Field` enum (`DigestWords`, boxed or unboxed). -/
def findDigestWordsDesc (enums : List Aiur.Generic.EnumDecl) (ty : Lower.Ty) :
    Option DigestWordsDesc :=
  let (nm?, boxed) := match ty with
    | .named nm [] => (some nm, false)
    | .ptr (.named nm []) => (some nm, true)
    | _ => (none, false)
  match nm? with
  | none => none
  | some nm =>
    if nm == "Obj" || nm == "Prog::Obj" then none
    else match enums.find? (·.name == nm) with
      | some ed =>
        match ed.constructors with
        | [c] =>
          if c.fields == List.replicate 8 .field then
            some { enumName := nm, ctorName := c.name, boxed }
          else none
        | _ => none
      | none => none

/-- Lowered `Prog` enum descriptor for a 2-ctor 0-field `Bool` enum (`falseCtor` at index 0,
`trueCtor` at index 1). -/
structure BoolEnumDesc where
  enumName : String
  falseCtor : String
  trueCtor : String
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Detect whether `ty` is a monomorphic 2-ctor 0-field enum (`Bool`). -/
def findBoolEnumDesc (enums : List Aiur.Generic.EnumDecl) (ty : Lower.Ty) :
    Option BoolEnumDesc :=
  match ty with
  | .named nm [] =>
    if nm == "Obj" || nm == "Prog::Obj" then none
    else match enums.find? (·.name == nm) with
      | some ed =>
        match ed.constructors with
        | [c0, c1] =>
          if c0.fields.isEmpty && c1.fields.isEmpty then
            some { enumName := nm, falseCtor := c0.name, trueCtor := c1.name }
          else none
        | _ => none
      | none => none
  | _ => none

/-- Lowered `Prog` enum descriptor for a 1-ctor 4-`Field` struct (e.g., `Crumb4` / 4-tuple). -/
structure QuadFieldDesc where
  enumName : String
  ctorName : String
  boxed : Bool
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Detect whether `ty` is a monomorphic 1-ctor 4-`Field` enum (`Crumb4`, boxed or unboxed). -/
def findQuadFieldDesc (enums : List Aiur.Generic.EnumDecl) (ty : Lower.Ty) :
    Option QuadFieldDesc :=
  let (nm?, boxed) := match ty with
    | .named nm [] => (some nm, false)
    | .ptr (.named nm []) => (some nm, true)
    | _ => (none, false)
  match nm? with
  | none => none
  | some nm =>
    if nm == "Obj" || nm == "Prog::Obj" then none
    else match enums.find? (·.name == nm) with
      | some ed =>
        match ed.constructors with
        | [c] =>
          if c.fields == List.replicate 4 .field then
            some { enumName := nm, ctorName := c.name, boxed }
          else none
        | _ => none
      | none => none

/-- Unpack a `DigestWordsDesc` value `e` into a `[Field; 8]` array expression. -/
private def unpackDigestWordsExpr (dw : DigestWordsDesc) (pfx : String) (e : Expr)
    (k : Expr → Expr) : Expr :=
  let scr := if dw.boxed then .load e else e
  let vs := (List.range 8).map fun i => s!"_bp_{pfx}_{i}"
  matchE scr
    [ (.construct (.named dw.enumName []) dw.ctorName (vs.map .bind),
       k (.array (vs.map vE))) ]

/-- Pack a `[Field; 8]` array expression `e` into a `DigestWordsDesc` value. -/
private def packDigestWordsExpr (dw : DigestWordsDesc) (e : Expr) : Expr :=
  letE "_bp_dw_out" e <|
  let node := .construct dw.enumName (some []) dw.ctorName
    ((List.range 8).map fun i => .index (vE "_bp_dw_out") i)
  if dw.boxed then .store node else node

/-- Lowered `Prog` enum descriptor for a 1-ctor 2-field `Addr64` struct (`lo, hi : DigestWords`). -/
structure Addr64Desc where
  enumName : String
  ctorName : String
  boxed : Bool
  loDesc : DigestWordsDesc
  hiDesc : DigestWordsDesc
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Detect whether `ty` is a monomorphic 1-ctor 2-field `Addr64` enum (`lo, hi : DigestWords`,
boxed or unboxed). -/
def findAddr64Desc (enums : List Aiur.Generic.EnumDecl) (ty : Lower.Ty) :
    Option Addr64Desc :=
  let (nm?, boxed) := match ty with
    | .named nm [] => (some nm, false)
    | .ptr (.named nm []) => (some nm, true)
    | _ => (none, false)
  match nm? with
  | none => none
  | some nm =>
    if nm == "Obj" || nm == "Prog::Obj" then none
    else match enums.find? (·.name == nm) with
      | some ed =>
        match ed.constructors with
        | [c] =>
          match c.fields with
          | [fLo, fHi] =>
            match findDigestWordsDesc enums fLo, findDigestWordsDesc enums fHi with
            | some loDesc, some hiDesc =>
              some { enumName := nm, ctorName := c.name, boxed, loDesc, hiDesc }
            | _, _ => none
          | _ => none
        | _ => none
      | none => none

/-- Pack a `[Field; 8]` array already bound to `varNm` into a `DigestWordsDesc` value
(no shadowing `let`, satisfying `InlineFuseProof.noLetShadowB`). -/
private def packDigestWordsVarExpr (dw : DigestWordsDesc) (varNm : String) : Expr :=
  let node := .construct dw.enumName (some []) dw.ctorName
    ((List.range 8).map fun i => .index (vE varNm) i)
  if dw.boxed then .store node else node

/-- Pack a `([Field; 8], [Field; 8])` tuple expression `e` into an `Addr64Desc` value. -/
private def packAddr64Expr (ad : Addr64Desc) (e : Expr) : Expr :=
  .letValue (.tuple [.bind "_bp_a64_lo", .bind "_bp_a64_hi"]) e <|
  let node := .construct ad.enumName (some []) ad.ctorName
    [ packDigestWordsVarExpr ad.loDesc "_bp_a64_lo"
    , packDigestWordsVarExpr ad.hiDesc "_bp_a64_hi" ]
  if ad.boxed then .store node else node

/-- Wrap a `Field` boolean (`0`/`1`) result `e` into `resTy` (`.field` or `BoolEnumDesc`). -/
private def wrapBoolResult? (enums : List Aiur.Generic.EnumDecl) (resTy : Lower.Ty)
    (e : Expr) : Option Expr :=
  if resTy == .field then some e
  else match findBoolEnumDesc enums resTy with
    | some bd =>
      some (matchE e
        [ (.literal 0, .construct bd.enumName (some []) bd.falseCtor [])
        , (.wildcard, .construct bd.enumName (some []) bd.trueCtor []) ])
    | none => none

/-- Wrap a `(Field, Field, Field, Field)` result `e` into `resTy` (tuple or `QuadFieldDesc`). -/
private def wrapQuadResult? (enums : List Aiur.Generic.EnumDecl) (resTy : Lower.Ty)
    (e : Expr) : Option Expr :=
  if resTy == .tuple [.field, .field, .field, .field] then some e
  else match findQuadFieldDesc enums resTy with
    | some qd =>
      let node := .construct qd.enumName (some []) qd.ctorName
        [vE "_bp_q0", vE "_bp_q1", vE "_bp_q2", vE "_bp_q3"]
      some (.letValue (.tuple [.bind "_bp_q0", .bind "_bp_q1", .bind "_bp_q2", .bind "_bp_q3"]) e
        (if qd.boxed then .store node else node))
    | none => none

/-- A single resolved `@[circuit_intrinsic "ixvm.bytes.*"]` / `"blake3.hash_*"` binding. -/
structure BytesPrimBinding where
  fnName : String
  op : BytesPrimOp
  canInline : Bool := false
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Configuration for `lowerBytesPrimOps` and `lowerBytesPrimProgram`. -/
structure BytesPrimConfig where
  bindings : List BytesPrimBinding := []
  enableBytes : Bool := true
  enableBlake3Fixed : Bool := true
  inlineOps : Bool := false
  pruneRoots : Option (List String) := none
  enums : List Aiur.Generic.EnumDecl := []
  /-- When `true`, `digest_to_stream` and `prepend_digest` also accept pre-Stage-A
  monomorphic `DataByteList` (`Prog::D<id>`) stream parameters/results by wrapping/unwrapping
  with the verified `WitnessIO` 4-byte unrolled `_ixvm_*_to_stream` / `_ixvm_stream_to_*`
  adapters (zero-cost no-op once Stage A converts `ByteList → Bytes::Stream`). -/
  useIxvmStreamAdapters : Bool := false
  deriving Repr, Inhabited

/-- Whether `op` is enabled under `cfg`. -/
def bytesPrimOpEnabled (cfg : BytesPrimConfig) (op : BytesPrimOp) : Bool :=
  match op.family with
  | .bytes => cfg.enableBytes
  | .blake3Fixed => cfg.enableBlake3Fixed

/-- Direct call expression for a canonical `BytesPrimOp` application. -/
def bytesPrimOpExpr (op : BytesPrimOp) (args : List Expr) : Option Expr :=
  if args.length == op.arity then
    some (callE op.qualifiedCall args)
  else none

/-- Permit unboxing a single `Obj`-boxed `UInt8` parameter (`Obj::N(b)`) ONLY for
`.byteCrumbs4` when `resTy` is non-`Obj` and `enums` declares `Obj::N`. -/
private def allowObjParamForOp (enums : List Aiur.Generic.EnumDecl) (op : BytesPrimOp)
    (params : List (String × Lower.Ty)) (resTy : Lower.Ty) : Bool :=
  match op, params with
  | .byteCrumbs4, [(_, bTy)] =>
    bTy == Lower.objTy && !isObjTy resTy &&
      enums.any fun ed => ed.name == Lower.objName && ed.constructors.any (·.name == "N")
  | _, _ => false

/-- Synthesize a strictly plain (`Lower.isPlainExpr = true`) function body for `op` matching
`params` and `resTy`.
Supports:
1. Exact canonical `BytesPrim` ABI (`Bytes::AddressRef`, `[Field; 8]`, `Bytes::Stream`,
   `UInt64::U64`, `Field`, `(Field, Field, Field, Field)`),
2. Monomorphic lowered struct/enum ABIs (`DigestWordsDesc`, `BoolEnumDesc`, `QuadFieldDesc`,
   stream-variant `u64_to_stream` / `u64_from_stream`, and `Bytes::Stream` `addr_eq`), and
3. `Obj::N(b)` unboxing strictly for `.byteCrumbs4` (`UInt8` parameter boxed in `Prog::Obj`),
   while rejecting `Prog::Obj` (`isObjTy`) fail-closed everywhere else. -/
def bytesPrimOpBody (op : BytesPrimOp) (params : List (String × Lower.Ty))
    (resTy : Lower.Ty) (enums : List Aiur.Generic.EnumDecl := [])
    (useIxvmStreamAdapters : Bool := false) : Option Expr :=
  if (params.any (fun p => isObjTy p.2) || isObjTy resTy) &&
      !allowObjParamForOp enums op params resTy then
    none
  else if params.map Prod.snd == op.canonicalParamTys && resTy == op.canonicalResultTy then
    some (callE op.qualifiedCall (params.map fun p => vE p.1))
  else
    match op, params with
    | .addrEq, [(aNm, aTy), (bNm, bTy)] =>
      if aTy == addressRefTy && bTy == addressRefTy then
        wrapBoolResult? enums resTy (callE "BytesPrim::addr_eq" [vE aNm, vE bNm])
      else if aTy == byteStreamTy && bTy == byteStreamTy then
        wrapBoolResult? enums resTy (callE "BytesPrim::bytes_eq_8" [vE aNm, vE bNm])
      else match findDigestWordsDesc enums aTy, findDigestWordsDesc enums bTy with
        | some dwA, some dwB =>
          if dwA == dwB then
            wrapBoolResult? enums resTy <|
              unpackDigestWordsExpr dwA "a" (vE aNm) fun ea =>
              unpackDigestWordsExpr dwB "b" (vE bNm) fun eb =>
              callE "BytesPrim::digest_words_eq" [ea, eb]
          else none
        | _, _ => none
    | .digestWordsEq, [(aNm, aTy), (bNm, bTy)] =>
      if aTy == digestWordsTy && bTy == digestWordsTy then
        wrapBoolResult? enums resTy (callE "BytesPrim::digest_words_eq" [vE aNm, vE bNm])
      else match findDigestWordsDesc enums aTy, findDigestWordsDesc enums bTy with
        | some dwA, some dwB =>
          if dwA == dwB then
            wrapBoolResult? enums resTy <|
              unpackDigestWordsExpr dwA "a" (vE aNm) fun ea =>
              unpackDigestWordsExpr dwB "b" (vE bNm) fun eb =>
              callE "BytesPrim::digest_words_eq" [ea, eb]
          else none
        | _, _ => none
    | .byteCrumbs4, [(bNm, bTy)] =>
      if bTy == .field then
        wrapQuadResult? enums resTy (callE "BytesPrim::byte_crumbs4" [vE bNm])
      else if bTy == Lower.objTy &&
          enums.any (fun ed => ed.name == Lower.objName && ed.constructors.any (·.name == "N")) then
        (wrapQuadResult? enums resTy (callE "BytesPrim::byte_crumbs4" [vE "_bp_b"])).map
          fun out => .letValue (Lower.pN (.bind "_bp_b")) (vE bNm) out
      else none
    | .digestToAddr, [(dNm, dTy)] =>
      if resTy == addressRefTy then
        match findDigestWordsDesc enums dTy with
        | some dw =>
          some (unpackDigestWordsExpr dw "d" (vE dNm) fun ed =>
            callE "BytesPrim::digest_to_addr" [ed])
        | none => none
      else none
    | .addrToDigest, [(aNm, aTy)] =>
      if aTy == addressRefTy then
        match findDigestWordsDesc enums resTy with
        | some dw =>
          some (packDigestWordsExpr dw (callE "BytesPrim::addr_to_digest" [vE aNm]))
        | none => none
      else none
    | .digestToStream, [(dNm, dTy)] =>
      if resTy == byteStreamTy then
        match findDigestWordsDesc enums dTy with
        | some dw =>
          some (unpackDigestWordsExpr dw "d" (vE dNm) fun ed =>
            callE "BytesPrim::digest_to_stream" [ed])
        | none => none
      else if useIxvmStreamAdapters then
        match findDigestWordsDesc enums dTy, CompressionIntrinsics.findDataByteListDesc enums resTy with
        | some dw, some dOut =>
          some (callE (WitnessIO.streamToDataByteListName dOut)
            [unpackDigestWordsExpr dw "d" (vE dNm) fun ed =>
              callE "BytesPrim::digest_to_stream" [ed]])
        | _, _ => none
      else none
    | .prependDigest, [(dNm, dTy), (tNm, tTy)] =>
      if tTy == byteStreamTy && resTy == byteStreamTy then
        match findDigestWordsDesc enums dTy with
        | some dw =>
          some (unpackDigestWordsExpr dw "d" (vE dNm) fun ed =>
            callE "BytesPrim::prepend_digest" [ed, vE tNm])
        | none => none
      else if useIxvmStreamAdapters then
        match findDigestWordsDesc enums dTy with
        | some dw =>
          let sInE? : Option Expr :=
            if tTy == byteStreamTy then some (vE tNm)
            else (CompressionIntrinsics.findDataByteListDesc enums tTy).map fun dIn =>
              callE (WitnessIO.dataByteListToStreamName dIn) [vE tNm]
          let wrapOut? : Option (Expr → Expr) :=
            if resTy == byteStreamTy then some id
            else (CompressionIntrinsics.findDataByteListDesc enums resTy).map fun dOut =>
              fun e => callE (WitnessIO.streamToDataByteListName dOut) [e]
          match sInE?, wrapOut? with
          | some sInE, some wrapOut =>
            some (wrapOut <| unpackDigestWordsExpr dw "d" (vE dNm) fun ed =>
              callE "BytesPrim::prepend_digest" [ed, sInE])
          | _, _ => none
        | none => none
      else none
    | .bytesEq8, [(aNm, aTy), (bNm, bTy)] =>
      if aTy == byteStreamTy && bTy == byteStreamTy then
        wrapBoolResult? enums resTy (callE "BytesPrim::bytes_eq_8" [vE aNm, vE bNm])
      else none
    | .u64ToLe, [(xNm, .field), (tNm, tTy)] =>
      if tTy == byteStreamTy && resTy == byteStreamTy then
        some (callE "BytesPrim::u64_to_stream" [vE xNm, vE tNm])
      else none
    | .u64FromLe, [(sNm, sTy)] =>
      if sTy == byteStreamTy && resTy == .tuple [.field, .field, byteStreamTy] then
        some (callE "BytesPrim::u64_from_stream" [vE sNm])
      else none
    | .blake3HashLeaf33, [(dNm, dTy)] =>
      match findDigestWordsDesc enums dTy, findDigestWordsDesc enums resTy with
      | some dwIn, some dwOut =>
        some (unpackDigestWordsExpr dwIn "d" (vE dNm) fun ed =>
          packDigestWordsExpr dwOut (callE "BytesPrim::blake3_hash_leaf33" [ed]))
      | _, _ => none
    | .blake3HashNode65, [(lNm, lTy), (rNm, rTy)] =>
      match findDigestWordsDesc enums lTy, findDigestWordsDesc enums rTy,
            findDigestWordsDesc enums resTy with
      | some dwL, some dwR, some dwOut =>
        some (unpackDigestWordsExpr dwL "l" (vE lNm) fun el =>
          unpackDigestWordsExpr dwR "r" (vE rNm) fun er =>
          packDigestWordsExpr dwOut (callE "BytesPrim::blake3_hash_node65" [el, er]))
      | _, _, _ => none
    | .blake3HashProj, [(tbNm, .field), (iNm, .field), (hcNm, .field), (cNm, .field), (bNm, bTy)] =>
      match findDigestWordsDesc enums bTy, findDigestWordsDesc enums resTy with
      | some dwIn, some dwOut =>
        some (unpackDigestWordsExpr dwIn "b" (vE bNm) fun eb =>
          packDigestWordsExpr dwOut
            (callE "BytesPrim::blake3_hash_proj" [vE tbNm, vE iNm, vE hcNm, vE cNm, eb]))
      | _, _ => none
    | .b2m16Compress64,
        [(hlNm, hlTy), (hhNm, hhTy), (m0Nm, m0Ty), (m1Nm, m1Ty),
         (m2Nm, m2Ty), (m3Nm, m3Ty), (tlNm, .field), (thNm, .field), (ilNm, .field)] =>
      match findDigestWordsDesc enums hlTy, findDigestWordsDesc enums hhTy,
            findDigestWordsDesc enums m0Ty, findDigestWordsDesc enums m1Ty,
            findDigestWordsDesc enums m2Ty, findDigestWordsDesc enums m3Ty,
            findAddr64Desc enums resTy with
      | some dwHL, some dwHH, some dwM0, some dwM1, some dwM2, some dwM3, some adOut =>
        some (unpackDigestWordsExpr dwHL "hl" (vE hlNm) fun ehl =>
          unpackDigestWordsExpr dwHH "hh" (vE hhNm) fun ehh =>
          unpackDigestWordsExpr dwM0 "m0" (vE m0Nm) fun em0 =>
          unpackDigestWordsExpr dwM1 "m1" (vE m1Nm) fun em1 =>
          unpackDigestWordsExpr dwM2 "m2" (vE m2Nm) fun em2 =>
          unpackDigestWordsExpr dwM3 "m3" (vE m3Nm) fun em3 =>
          packAddr64Expr adOut
            (callE "BytesPrim::b2m16_compress64"
              [ehl, ehh, em0, em1, em2, em3, vE tlNm, vE thNm, vE ilNm]))
      | _, _, _, _, _, _, _ => none
    | .pack16Mod,
        [(b0, .field), (b1, .field), (b2, .field), (b3, .field),
         (b4, .field), (b5, .field), (b6, .field), (b7, .field),
         (b8, .field), (b9, .field), (b10, .field), (b11, .field),
         (b12, .field), (b13, .field), (b14, .field), (b15, .field)] =>
      wrapQuadResult? enums resTy
        (callE "BytesPrim::pack_16bytes_mod"
          [vE b0, vE b1, vE b2, vE b3, vE b4, vE b5, vE b6, vE b7,
           vE b8, vE b9, vE b10, vE b11, vE b12, vE b13, vE b14, vE b15])
    | _, _ => none

/-- Inline a direct canonical call to a bound `BytesPrimOp` when `inlineOps = true`. -/
def lowerBytesPrimCall (bindings : List BytesPrimBinding) (inlineOps : Bool)
    (nm : String) (targs : Option (List Lower.Ty)) (xs' : List Expr) : Expr :=
  if inlineOps then
    match bindings.find? (·.fnName == nm) with
    | some b =>
      if b.canInline && targs == some [] then
        (bytesPrimOpExpr b.op xs').getD (.call nm targs xs')
      else .call nm targs xs'
    | none => .call nm targs xs'
  else .call nm targs xs'

mutual

def lowerBytesPrimExpr (bindings : List BytesPrimBinding) (inlineOps : Bool) : Expr → Expr
  | .call nm targs xs =>
    lowerBytesPrimCall bindings inlineOps nm targs (lowerBytesPrimExprList bindings inlineOps xs)
  | .tuple xs => .tuple (lowerBytesPrimExprList bindings inlineOps xs)
  | .array xs => .array (lowerBytesPrimExprList bindings inlineOps xs)
  | .repeat x n => .repeat (lowerBytesPrimExpr bindings inlineOps x) n
  | .index x i => .index (lowerBytesPrimExpr bindings inlineOps x) i
  | .slice x a b => .slice (lowerBytesPrimExpr bindings inlineOps x) a b
  | .builtin op xs => .builtin op (lowerBytesPrimExprList bindings inlineOps xs)
  | .update ps xs => .update ps (lowerBytesPrimExprList bindings inlineOps xs)
  | .record h xs => .record h (lowerBytesPrimExprList bindings inlineOps xs)
  | .member x f => .member (lowerBytesPrimExpr bindings inlineOps x) f
  | .construct nm targs ctor xs =>
    .construct nm targs ctor (lowerBytesPrimExprList bindings inlineOps xs)
  | .constructAs ps t ctor xs =>
    .constructAs ps t ctor (lowerBytesPrimExprList bindings inlineOps xs)
  | .project x i => .project (lowerBytesPrimExpr bindings inlineOps x) i
  | .letValue p x b =>
    .letValue p (lowerBytesPrimExpr bindings inlineOps x) (lowerBytesPrimExpr bindings inlineOps b)
  | .store x => .store (lowerBytesPrimExpr bindings inlineOps x)
  | .load x => .load (lowerBytesPrimExpr bindings inlineOps x)
  | .hint ty x ch => .hint ty (lowerBytesPrimExpr bindings inlineOps x) ch
  | .neg x => .neg (lowerBytesPrimExpr bindings inlineOps x)
  | .binary op x y =>
    .binary op (lowerBytesPrimExpr bindings inlineOps x) (lowerBytesPrimExpr bindings inlineOps y)
  | .matchValue s arms =>
    .matchValue (lowerBytesPrimExpr bindings inlineOps s) (lowerBytesPrimArms bindings inlineOps arms)
  | .literal n => .literal n
  | .var s => .var s
  | .global nm targs => .global nm targs
  | .control k b => .control k b

def lowerBytesPrimExprList (bindings : List BytesPrimBinding) (inlineOps : Bool) :
    List Expr → List Expr
  | [] => []
  | x :: xs => lowerBytesPrimExpr bindings inlineOps x :: lowerBytesPrimExprList bindings inlineOps xs

def lowerBytesPrimArms (bindings : List BytesPrimBinding) (inlineOps : Bool) :
    List (Pat × Expr) → List (Pat × Expr)
  | [] => []
  | (p, b) :: rest => (p, lowerBytesPrimExpr bindings inlineOps b) :: lowerBytesPrimArms bindings inlineOps rest

end

/-- Rewrite one lowered function `f` under active `BytesPrimBinding`s. -/
def lowerBytesPrimFn (bindings : List BytesPrimBinding) (inlineOps : Bool)
    (f : Fn) (enums : List Aiur.Generic.EnumDecl := [])
    (useIxvmStreamAdapters : Bool := false) : Fn :=
  match bindings.find? (·.fnName == f.name) with
  | some b =>
    if f.typeParams.isEmpty then
      match bytesPrimOpBody b.op f.params f.result enums useIxvmStreamAdapters with
      | some body' => { f with body := body' }
      | none => { f with body := lowerBytesPrimExpr bindings inlineOps f.body }
    else { f with body := lowerBytesPrimExpr bindings inlineOps f.body }
  | none => { f with body := lowerBytesPrimExpr bindings inlineOps f.body }

/-- Active bindings enabled by `cfg : BytesPrimConfig`. -/
def activeBytesPrimBindings (cfg : BytesPrimConfig) : List BytesPrimBinding :=
  cfg.bindings.filter (fun b => bytesPrimOpEnabled cfg b.op)

private def dedupBytesFnsByName : List Fn → List String → List Fn
  | [], _ => []
  | f :: rest, seen =>
    if seen.contains f.name then dedupBytesFnsByName rest seen
    else f :: dedupBytesFnsByName rest (f.name :: seen)

private theorem mem_dedupBytesFnsByName {xs : List Fn} {seen : List String} {g : Fn}
    (h : g ∈ dedupBytesFnsByName xs seen) : g ∈ xs := by
  induction xs generalizing seen with
  | nil => cases h
  | cons f rest ih =>
    unfold dedupBytesFnsByName at h
    split at h
    · exact List.mem_cons_of_mem _ (ih h)
    · rcases List.mem_cons.mp h with rfl | hm
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hm)

/-- `WitnessIO` byte-list adapters demanded by a single bound `BytesPrim` function when
`useIxvmStreamAdapters = true` and `enums ≠ []`. Returns `[]` whenever `useIxvmStreamAdapters = false`
or when Stage A has already converted `ByteList → Bytes::Stream`. -/
def adaptersForBytesPrimFn (enums : List Aiur.Generic.EnumDecl)
    (useIxvmStreamAdapters : Bool) (b : BytesPrimBinding) (f : Fn) : List Fn :=
  if !useIxvmStreamAdapters || enums.isEmpty || !f.typeParams.isEmpty then []
  else
    match b.op, f.params with
    | .digestToStream, [(_, dTy)] =>
      if f.result == byteStreamTy then []
      else if (findDigestWordsDesc enums dTy).isSome then
        match CompressionIntrinsics.findDataByteListDesc enums f.result with
        | some dOut => [WitnessIO.streamToDataByteListFn dOut]
        | none => []
      else []
    | .prependDigest, [(_, dTy), (_, tTy)] =>
      if tTy == byteStreamTy && f.result == byteStreamTy then []
      else if (findDigestWordsDesc enums dTy).isSome then
        let inA :=
          if tTy == byteStreamTy then []
          else match CompressionIntrinsics.findDataByteListDesc enums tTy with
            | some dIn => [WitnessIO.dataByteListToStreamFn dIn]
            | none => []
        let outA :=
          if f.result == byteStreamTy then []
          else match CompressionIntrinsics.findDataByteListDesc enums f.result with
            | some dOut => [WitnessIO.streamToDataByteListFn dOut]
            | none => []
        inA ++ outA
      else []
    | _, _ => []

/-- Collect deduplicated `WitnessIO` `DataByteList ↔ Bytes::Stream` adapter functions demanded by
`active` when `useIxvmStreamAdapters = true` (empty when `false` or `enums = []`). -/
def demandedBytesPrimAdapters (enums : List Aiur.Generic.EnumDecl)
    (useIxvmStreamAdapters : Bool) (active : List BytesPrimBinding) (fns : List Fn) : List Fn :=
  if !useIxvmStreamAdapters || enums.isEmpty then []
  else
    let raw := fns.flatMap fun f =>
      match active.find? (·.fnName == f.name) with
      | some b => adaptersForBytesPrimFn enums true b f
      | none => []
    dedupBytesFnsByName raw (fns.map (·.name))

/-- Lower all functions in `fns` under `cfg` (without reachability pruning). -/
def lowerBytesPrimOpsCore (cfg : BytesPrimConfig) (fns : List Fn) : List Fn :=
  let active := activeBytesPrimBindings cfg
  if active.isEmpty then fns
  else
    let lowered := fns.map fun f =>
      lowerBytesPrimFn active cfg.inlineOps f cfg.enums cfg.useIxvmStreamAdapters
    if cfg.useIxvmStreamAdapters then
      lowered ++ demandedBytesPrimAdapters cfg.enums true active fns
    else lowered

/-- Lower all functions in `fns` under `cfg` and optionally prune unreachable functions. -/
def lowerBytesPrimOps (cfg : BytesPrimConfig) (fns : List Fn) : List Fn :=
  let lowered := lowerBytesPrimOpsCore cfg fns
  match cfg.pruneRoots with
  | some roots => pruneUnreachable roots lowered
  | none => lowered

/-- Apply `lowerBytesPrimOps` to a `TypedLower.LoweredProgram` and recompute its `TableTier`. -/
def lowerBytesPrimProgram (cfg : BytesPrimConfig) (lp : LoweredProgram) : LoweredProgram :=
  let cfg' := if cfg.enums.isEmpty then { cfg with enums := lp.program.enums } else cfg
  let fns' := lowerBytesPrimOps cfg' lp.program.functions
  let tier' := FieldLower.computeTier fns'
  { lp with
    program := { lp.program with functions := fns' }
    tier := tier' }

private def gkeySourceCId? : IxCC.Key.GKey → Option IxCC.Src.CId
  | .const c _ | .byName c _ => some c
  | .spec g _ | .worker g _ | .entry g _ => gkeySourceCId? g
  | .recStar _ _ | .wrapper _ _ | .lam _ _ | .dispatch _ => none

private def funAddress? (src : IxCC.Src.Program) (fd : IxCC.Fir.Fun) :
    Option IxCC.Ixon.Address :=
  (gkeySourceCId? fd.key).bind fun cid => (src.entry? cid).map (·.addr)

private def digestSourceLayout (op : BytesPrimOp) (addr : String)
    (enums : List Aiur.Generic.EnumDecl) (params : List Lower.Ty) (result : Lower.Ty) : Bool :=
  let digestOk := fun (ty : Lower.Ty) => match ty with
    | .named _ [] => (findDigestWordsDesc enums ty).isSome
    | _ => false
  let bytesOk := (CompressionIntrinsics.findDataByteListDesc enums result).isSome
  match op, params with
  | .digestToStream, [digest] =>
    addr == "cbcaaafd9e5636d531401a40836731ac7f5a0f9ee54bfc8aa646374a912828f2" &&
      bytesOk && digestOk digest
  | .prependDigest, [digest, tail] =>
    addr == "e59dd145561bf1e54a557a7d63255ba6b68c965e2692145b50fad7228654a864" &&
      bytesOk && tail == result && digestOk digest
  | _, _ => false

/-- The structured ABI retains a typed byte list. The two pinned Wire definitions serialize
digest words directly into that list in Lean. Their content addresses also identify their
dependencies. Other bodies carrying the same intrinsic name still require an adapter. -/
private def keepDigestSource (src : IxCC.Src.Program) (fd : IxCC.Fir.Fun) (op : BytesPrimOp)
    (fnDef : Fn) (enums : List Aiur.Generic.EnumDecl) : Bool := Id.run do
  if fd.body matches .trap then return false
  let some cid := gkeySourceCId? fd.key | return false
  let some (.defn .defn .safe _ _ (.lam ..)) := src.decl? cid | return false
  let some entry := src.entry? cid | return false
  return digestSourceLayout op entry.addr.toHex enums (fnDef.params.map Prod.snd) fnDef.result

#guard Id.run do
  let bytes : Lower.Ty := .named "Bytes" []
  let digest : Lower.Ty := .named "Digest" []
  let enums : List Aiur.Generic.EnumDecl := [
    { name := "Bytes", constructors := [{ name := "nil", fields := [] }, { name := "cons", fields := [.field, .ptr bytes] }] },
    { name := "Digest", constructors := [{ name := "mk", fields := List.replicate 8 .field }] }]
  let convert := "cbcaaafd9e5636d531401a40836731ac7f5a0f9ee54bfc8aa646374a912828f2"
  let prepend := "e59dd145561bf1e54a557a7d63255ba6b68c965e2692145b50fad7228654a864"
  return digestSourceLayout .digestToStream convert enums [digest] bytes &&
    digestSourceLayout .prependDigest prepend enums [digest, bytes] bytes &&
    !digestSourceLayout .digestToStream prepend enums [digest] bytes &&
    !digestSourceLayout .digestToStream convert enums [Lower.objTy] bytes &&
    !digestSourceLayout .prependDigest prepend enums [digest, byteStreamTy] bytes &&
    !digestSourceLayout .digestToStream convert enums [digest] Lower.objTy

/-- Resolve all `@[circuit_intrinsic "ixvm.bytes.*"]` / `"blake3.hash_*"` directives from
a `Schedule.CircuitSchedule` into concrete `BytesPrimBinding`s against `fns` and `enums`. -/
def resolveBytesPrimBindings (src : IxCC.Src.Program) (P : IxCC.Fir.Program)
    (resolvedSched : Schedule.CircuitSchedule) (fns : List Fn)
    (enums : List Aiur.Generic.EnumDecl := [])
    (useIxvmStreamAdapters : Bool := false) : List BytesPrimBinding :=
  P.funList.filterMap fun (fid, fd) => do
    let fs := resolvedSched.forFun fid (funAddress? src fd)
    let intrName ← fs.intrinsic
    let op ← BytesPrimOp.ofIntrinsicName? intrName
    let nm := funName fid
    let fnDef ← fns.find? (·.name == nm)
    if !fnDef.typeParams.isEmpty then none
    else if (bytesPrimOpBody op fnDef.params fnDef.result enums useIxvmStreamAdapters).isSome then
      let isCanonical :=
        fnDef.params.map Prod.snd == op.canonicalParamTys && fnDef.result == op.canonicalResultTy
      some { fnName := nm, op, canInline := isCanonical }
    else none

/-- Fail-closed validation: verify every function carrying an enabled `"ixvm.bytes.*"` or
`"blake3.hash_*"` directive matched `bytesPrimOpBody` (strictly rejecting `Rep.obj`). -/
def validateBytesPrimBindings (src : IxCC.Src.Program) (P : IxCC.Fir.Program)
    (resolvedSched : Schedule.CircuitSchedule) (fns : List Fn)
    (enums : List Aiur.Generic.EnumDecl)
    (enableBytes enableBlake3Fixed : Bool := true)
    (allowPinnedSource : Bool := false)
    (useIxvmStreamAdapters : Bool := false) : Except String Unit := do
  for (fid, fd) in P.funList do
    let fs := resolvedSched.forFun fid (funAddress? src fd)
    if let some intrName := fs.intrinsic then
      if let some op := BytesPrimOp.ofIntrinsicName? intrName then
        let enabled := match op.family with
          | .bytes => enableBytes
          | .blake3Fixed => enableBlake3Fixed
        if enabled then
          let nm := funName fid
          match fns.find? (·.name == nm) with
          | none =>
            throw s!"bytes primitive intrinsic '{intrName}' on {nm}: lowered function missing"
          | some fnDef =>
            if !fnDef.typeParams.isEmpty then
              throw s!"bytes primitive intrinsic '{intrName}' on {nm}: polymorphic function not supported"
            if (bytesPrimOpBody op fnDef.params fnDef.result enums useIxvmStreamAdapters).isNone &&
                !(allowPinnedSource && keepDigestSource src fd op fnDef enums) then
              throw s!"bytes primitive intrinsic '{intrName}' on {nm}: unsupported/Rep.obj signature (params={reprStr fnDef.params}, result={reprStr fnDef.result})"


/-! ## Section 4: Demand-Driven Multi-Field Linker & Computable World Check -/

mutual

private def exprHasPrefix (pfx : String) : Expr → Bool
  | .call nm _ xs => nm.startsWith pfx || exprListHasPrefix pfx xs
  | .tuple xs | .array xs | .builtin _ xs | .update _ xs | .record _ xs
  | .construct _ _ _ xs | .constructAs _ _ _ xs => exprListHasPrefix pfx xs
  | .repeat x _ | .index x _ | .slice x _ _ | .member x _ | .project x _
  | .store x | .load x | .hint _ x _ | .neg x => exprHasPrefix pfx x
  | .binary _ x y | .letValue _ x y => exprHasPrefix pfx x || exprHasPrefix pfx y
  | .matchValue s arms => exprHasPrefix pfx s || armsHasPrefix pfx arms
  | .literal _ | .var _ | .global _ _ | .control _ _ => false

private def exprListHasPrefix (pfx : String) : List Expr → Bool
  | [] => false
  | x :: xs => exprHasPrefix pfx x || exprListHasPrefix pfx xs

private def armsHasPrefix (pfx : String) : List (Pat × Expr) → Bool
  | [] => false
  | (_, b) :: rest => exprHasPrefix pfx b || armsHasPrefix pfx rest

end

private def fnHasPrefix (pfx : String) (f : Fn) : Bool :=
  exprHasPrefix pfx f.body

/-- True iff any function in `fns` invokes a `BytesPrim::*` chip. -/
def usesBytesPrimLibrary (fns : List Fn) : Bool :=
  fns.any (fnHasPrefix "BytesPrim::")

/-- Deduplicated demand-driven multi-field linker appending `BytesPrimSpec.bytesPrimModule`
(and its base `U8`/`U32`/`U64`/`List`/`Field`/`Bytes`/`Blake3`/`IxVMIO` dependencies)
whenever referenced or requested via `forceBytesPrim`. -/
def linkedProgramWithBytesPrimNat (cfg : LinkConfig) (lp : LoweredProgram)
    (forceBytesPrim : Bool := false) : Aiur.Modules.Program Nat :=
  let prog := match cfg.aliasSpec? with
    | some spec => spec.prog
    | none => lp.program
  let fns := prog.functions
  let needBytesPrim := forceBytesPrim || usesBytesPrimLibrary fns
  let needBlake3 := cfg.linkBlake3 || needBytesPrim || usesBlake3Library fns
  let needGoldilocks := cfg.emulateGoldilocks || usesGoldilocksLibrary fns
  let needStarkIO := cfg.witnessIO || usesStarkIOLibrary fns
  let needKzgIO := cfg.witnessIO || usesKzgIOLibrary fns
  let needIxvmIO := cfg.witnessIO || needBytesPrim || usesIxvmIOLibrary fns
  let needBytes := needBytesPrim || needBlake3 || needStarkIO || needKzgIO || needIxvmIO ||
    fns.any (fnHasPrefix "Bytes::")
  let needLists := needBytes || needBlake3 || needStarkIO || needKzgIO || needIxvmIO ||
    fns.any (fnHasPrefix "Lists::")
  let needU64 := lp.tier == .u64 || needBytesPrim || needBlake3
  let needU32 := lp.tier == .u32 || needU64 || needKzgIO || needIxvmIO
  let needU8 := needU32 || needGoldilocks || needBytes || needStarkIO || needIxvmIO
  let needU8Byte := lp.tier == .byte256
  let needFields := FieldLower.usesFieldsLibrary fns || needBlake3 || needGoldilocks
  let acc : Aiur.Modules.Program Nat := {}
  let acc := if needU8Byte then acc.append TypedLower.u8ByteModule else acc
  let acc := if needU8 then acc.append Aiur.Library.U8.source else acc
  let acc := if needU32 then acc.append Aiur.Library.U32.declarations else acc
  let acc := if needU64 then acc.append Aiur.Library.U64.declarations else acc
  let acc := if needLists then acc.append Aiur.Library.List.declarations else acc
  let acc := if needFields then acc.append Aiur.Library.Field.declarations else acc
  let acc := if needBytes then acc.append Aiur.Library.Bytes.declarations else acc
  let acc := if needBlake3 then acc.append Aiur.Library.Blake3.declarations else acc
  let acc := if needBytesPrim then acc.append Aiur.Library.Blake2b512.declarations else acc
  let acc := if needGoldilocks then
    acc.append (if cfg.emulateGoldilocks then Aiur.Library.Field.Goldilocks.Emulated.declarations
                else Aiur.Library.Field.Goldilocks.declarations)
    else acc
  let acc := if needStarkIO then acc.append WitnessIO.starkIOModule else acc
  let acc := if needKzgIO then acc.append WitnessIO.kzgIOModule else acc
  let acc := if needIxvmIO then acc.append WitnessIO.ixvmIOModule else acc
  let acc := if needBytesPrim then acc.append bytesPrimModule else acc
  let progMod : Aiur.Modules.Program Nat :=
    { modules := [{ name := moduleName, body := .definitions { program := prog } }] }
  let acc := acc.append progMod
  match cfg.aliasSpec?.bind (·.extraModule?) with
  | some extraMod => acc.append { modules := [extraMod] }
  | none => acc

/-- Field-polymorphic wrapper around `linkedProgramWithBytesPrimNat`. -/
def linkedProgramWithBytesPrim (F : Type) [NatCast F] (cfg : LinkConfig)
    (lp : LoweredProgram) (forceBytesPrim : Bool := false) : Aiur.Modules.Program F :=
  (linkedProgramWithBytesPrimNat cfg lp forceBytesPrim).toField F

/-- Computable world check extending `CompressionIntrinsics.checkCompressionWorld` with
demand-gated `BytesPrimSpec.checkBytesPrimWorld`. -/
def checkBytesPrimLinkedWorld {F : Type} [Field F] [DecidableEq F]
    (s : Aiur.Generic.Source F) (lp : LoweredProgram)
    (aliasSpec? : Option AliasSpec := none) : Bool :=
  checkCompressionWorld s lp aliasSpec? &&
  (!usesBytesPrimLibrary lp.program.functions || checkBytesPrimWorld s)


end IxCC.AiurBackend.BytesPrimLink

namespace IxCC.AiurBackend.CodecPrimLink

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.AiurBackend.Lower
  (Expr Pat Fn natLimit moduleName qualified qualifyName qualifyPat qualifyExpr
   qualifyPatF qualifyExprF hasDoubleColon allDistinct allDistinct_iff_nodup
   isPlainExpr isPlainList isPlainArms isPlainExpr_qualifyExprF
   vE litE letE matchE callE funName entryName)
open IxCC.AiurBackend.Gadgets (WorldHasFn)
open IxCC.AiurBackend.TypedRep (Rep)
open IxCC.AiurBackend.TypedLower (LoweredProgram)
open IxCC.AiurBackend.InlineFuse (pruneUnreachable)
open IxCC.AiurBackend.WitnessIO (u8Ty byteStreamTy)
open IxCC.AiurBackend.CompressionIntrinsics
  (AliasSpec LinkConfig
   usesGoldilocksLibrary usesBlake3Library usesStarkIOLibrary usesKzgIOLibrary
   usesIxvmIOLibrary checkCompressionWorld)
open IxCC.AiurBackend.CodecPrimSpec
  (codecPrimModule checkCodecPrimWorld checkCodecPrimBaseFns checkCodecPrimFunctions qualifyName_ixCodec)

/-! ## Section 1: Generic Codec Primitive Taxonomy (`CodecPrimOp`) -/

/-- Family classification for demand-gating `IxCodec` intrinsic lowering. -/
inductive CodecPrimFamily where
  | varint
  | fixed
  | slice
  | write
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Verified generic codec primitive operations backed by `CodecPrimSpec.codecPrimModule`. -/
inductive CodecPrimOp where
  | readTag0
  | readTag2
  | readTag4
  | readU64Le
  | readAddr32
  | readBytesSlice
  | skipBytesN
  | writeU32Le
  | writeTag0
  | writeTag4
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Parse `@[circuit_intrinsic "ixvm.codec.*"]` into a `CodecPrimOp`. -/
def CodecPrimOp.ofIntrinsicName? : String → Option CodecPrimOp
  | "ixvm.codec.read_tag0" => some .readTag0
  | "ixvm.codec.read_tag2" => some .readTag2
  | "ixvm.codec.read_tag4" => some .readTag4
  | "ixvm.codec.read_u64_le" => some .readU64Le
  | "ixvm.codec.read_addr32" => some .readAddr32
  | "ixvm.codec.read_bytes_slice" => some .readBytesSlice
  | "ixvm.codec.skip_bytes_n" => some .skipBytesN
  | "ixvm.codec.write_u32_le" => some .writeU32Le
  | "ixvm.codec.write_tag0" => some .writeTag0
  | "ixvm.codec.write_tag4" => some .writeTag4
  | _ => none

/-- Canonical `@[circuit_intrinsic "..."]` name for a `CodecPrimOp`. -/
def CodecPrimOp.intrinsicName : CodecPrimOp → String
  | .readTag0 => "ixvm.codec.read_tag0"
  | .readTag2 => "ixvm.codec.read_tag2"
  | .readTag4 => "ixvm.codec.read_tag4"
  | .readU64Le => "ixvm.codec.read_u64_le"
  | .readAddr32 => "ixvm.codec.read_addr32"
  | .readBytesSlice => "ixvm.codec.read_bytes_slice"
  | .skipBytesN => "ixvm.codec.skip_bytes_n"
  | .writeU32Le => "ixvm.codec.write_u32_le"
  | .writeTag0 => "ixvm.codec.write_tag0"
  | .writeTag4 => "ixvm.codec.write_tag4"

theorem CodecPrimOp.ofIntrinsicName?_roundtrip (op : CodecPrimOp) :
    CodecPrimOp.ofIntrinsicName? op.intrinsicName = some op := by
  cases op <;> rfl

/-- Family membership for a `CodecPrimOp`. -/
def CodecPrimOp.family : CodecPrimOp → CodecPrimFamily
  | .readTag0 | .readTag2 | .readTag4 => .varint
  | .readU64Le | .readAddr32 => .fixed
  | .readBytesSlice | .skipBytesN => .slice
  | .writeU32Le | .writeTag0 | .writeTag4 => .write

/-- Target Formal Aiur function suffix in `IxCodec`. -/
def CodecPrimOp.chipSuffix : CodecPrimOp → String
  | .readTag0 => "read_tag0"
  | .readTag2 => "read_tag2"
  | .readTag4 => "read_tag4"
  | .readU64Le => "read_u64_le"
  | .readAddr32 => "read_addr32"
  | .readBytesSlice => "read_bytes_slice"
  | .skipBytesN => "skip_bytes_n"
  | .writeU32Le => "write_u32_le"
  | .writeTag0 => "write_tag0"
  | .writeTag4 => "write_tag4"

/-- Fully qualified Formal Aiur target call `"IxCodec::<chip>"`. -/
def CodecPrimOp.qualifiedCall (op : CodecPrimOp) : String :=
  "IxCodec::" ++ op.chipSuffix

theorem qualifyName_codecPrimOp (op : CodecPrimOp) :
    qualifyName op.qualifiedCall = op.qualifiedCall :=
  qualifyName_ixCodec op.chipSuffix

/-- Expected Formal Aiur argument arity of `op`. -/
def CodecPrimOp.arity : CodecPrimOp → Nat
  | .readTag0 | .readTag2 | .readTag4 | .readAddr32 => 1
  | .readU64Le | .readBytesSlice | .skipBytesN | .writeU32Le | .writeTag0 => 2
  | .writeTag4 => 3

/-- Canonical zero-copy `IxCodec` parameter types (strictly unboxed `Field` & `Bytes::Stream`). -/
def CodecPrimOp.canonicalParamTys : CodecPrimOp → List Lower.Ty
  | .readTag0 | .readTag2 | .readTag4 | .readAddr32 => [byteStreamTy]
  | .readU64Le | .readBytesSlice | .skipBytesN | .writeU32Le | .writeTag0 => [.field, byteStreamTy]
  | .writeTag4 => [.field, .field, byteStreamTy]

/-- Canonical zero-copy `IxCodec` return type (native 1-column `Field` scalars & `Bytes::Stream`). -/
def CodecPrimOp.canonicalResultTy : CodecPrimOp → Lower.Ty
  | .readTag0 | .readU64Le => .tuple [.field, .field, .field, byteStreamTy]
  | .readTag2 | .readTag4 => .tuple [.field, .field, .field, .field, byteStreamTy]
  | .readAddr32 => .tuple [.field, .array .field 8, byteStreamTy]
  | .readBytesSlice => .tuple [.field, byteStreamTy, byteStreamTy]
  | .skipBytesN => .tuple [.field, byteStreamTy]
  | .writeU32Le | .writeTag0 | .writeTag4 => byteStreamTy

theorem CodecPrimOp.canonicalParamTys_length (op : CodecPrimOp) :
    op.canonicalParamTys.length = op.arity := by
  cases op <;> rfl

/-- Single resolved binding from a lowered `Prog::` function name to a `CodecPrimOp`.
`canInline` is `true` only for direct canonical zero-copy `Bytes::Stream` bindings. -/
structure CodecPrimBinding where
  fnName : String
  op : CodecPrimOp
  canInline : Bool := true
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Configuration for the `IxCodec` intrinsic lowering pass.
`splitTagToU32` controls whether adapted 4/5-field tag result structs receive `(lo32, hi32)`
(via `IxCodec::split_56_8_to_32_32`) or native `(lo56, hi8)` scalars. -/
structure CodecPrimConfig where
  bindings : List CodecPrimBinding := []
  enums : List Aiur.Generic.EnumDecl := []
  enableVarint : Bool := true
  enableFixed : Bool := true
  enableSlice : Bool := true
  enableWrite : Bool := true
  splitTagToU32 : Bool := false
  /-- When `true`, `DataByteList` (`Prog::D<id>`) stream adapters use the verified `WitnessIO`
  4-byte unrolled `_ixvm_*_to_stream` / `_ixvm_stream_to_*` helpers (which pass raw
  `World.checkFunction`, `TypedWorld.checkTypedWorld`, and `InlineFuse`, and are a zero-cost
  no-op once Stage A converts `ByteList → Bytes::Stream`). -/
  useIxvmStreamAdapters : Bool := false
  inlineOps : Bool := false
  pruneRoots : Option (List String) := none
  deriving BEq, Repr, Inhabited

/-- Active bindings enabled by family flags in `cfg`. -/
def activeCodecPrimBindings (cfg : CodecPrimConfig) : List CodecPrimBinding :=
  cfg.bindings.filter fun b =>
    match b.op.family with
    | .varint => cfg.enableVarint
    | .fixed => cfg.enableFixed
    | .slice => cfg.enableSlice
    | .write => cfg.enableWrite

/-! ## Section 2: Strictly Monomorphic Descriptors & `DataByteList` ↔ `Bytes::Stream` Adapters

Every descriptor strictly rejects `Rep.obj` (`Lower.objTy`): only unboxed `Field`,
`[Field; 8]`, `Bytes::Stream`, and pointer-boxed monomorphic `Prog::D<id>` enums/structs
are accepted! -/

/-- Strict monomorphic `Prog::D<id>` byte list (`nil () | cons (Field, &D<id>)`, NEVER `Obj`). -/
structure MonoByteListDesc where
  enumName : String
  nilCtor : String
  consCtor : String
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Recognize a strictly monomorphic byte list enum (`nil () | cons (Field, &D)`). -/
def findMonoByteListDesc (enums : List Aiur.Generic.EnumDecl) (ty : Lower.Ty) :
    Option MonoByteListDesc := do
  let .named nm [] := ty | none
  let d ← enums.find? (·.name == nm)
  if !d.typeParams.isEmpty then none
  else match d.constructors with
    | [c0, c1] =>
      let isNil (c : Aiur.Generic.ConstructorDecl) := c.fields.isEmpty
      let isCons (c : Aiur.Generic.ConstructorDecl) :=
        match c.fields with
        | [.field, .ptr (.named t [])] => t == nm
        | _ => false
      if isNil c0 && isCons c1 then some { enumName := nm, nilCtor := c0.name, consCtor := c1.name }
      else if isNil c1 && isCons c0 then some { enumName := nm, nilCtor := c1.name, consCtor := c0.name }
      else none
    | _ => none

/-- Byte-stream representation selector (strictly `Bytes::Stream` zero-copy or monomorphic `DataByteList`). -/
inductive StreamRepKind where
  | byteStream
  | dataByteList (d : MonoByteListDesc)
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Recognize either zero-copy `Bytes::Stream` or a strictly monomorphic `DataByteList`. -/
def findStreamRepKind (enums : List Aiur.Generic.EnumDecl) (ty : Lower.Ty) : Option StreamRepKind :=
  if ty == byteStreamTy then some .byteStream
  else (findMonoByteListDesc enums ty).map .dataByteList

/-- Strict 2-ctor 0-field `Bool` enum (`falseCtor ()`, `trueCtor ()`). -/
structure BoolEnumDesc where
  enumName : String
  falseCtor : String
  trueCtor : String
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Recognize a 2-ctor 0-field `Bool` enum (exact `C0`/`C1` or `False`/`True` ordering). -/
def findBoolEnumDesc (enums : List Aiur.Generic.EnumDecl) (ty : Lower.Ty) : Option BoolEnumDesc := do
  let .named nm [] := ty | none
  let d ← enums.find? (·.name == nm)
  if !d.typeParams.isEmpty then none
  else match d.constructors with
    | [c0, c1] =>
      if c0.fields.isEmpty && c1.fields.isEmpty then
        some { enumName := nm, falseCtor := c0.name, trueCtor := c1.name }
      else none
    | _ => none

/-- Strict boolean field representation (unboxed `Field` or 2-ctor `BoolEnumDesc`, NEVER `Obj`). -/
inductive BoolRepKind where
  | field
  | boolEnum (d : BoolEnumDesc)
  deriving BEq, DecidableEq, Repr, Inhabited

def findBoolRepKind (enums : List Aiur.Generic.EnumDecl) (ty : Lower.Ty) : Option BoolRepKind :=
  if ty == .field then some .field
  else (findBoolEnumDesc enums ty).map .boolEnum

/-- Strict 1-ctor 8-`Field` digest-word struct (NEVER `Obj`). -/
structure DigestWordsDesc where
  enumName : String
  mkCtor : String
  deriving BEq, DecidableEq, Repr, Inhabited

def findDigestWordsDesc (enums : List Aiur.Generic.EnumDecl) (ty : Lower.Ty) :
    Option DigestWordsDesc := do
  let .named nm [] := ty | none
  let d ← enums.find? (·.name == nm)
  if !d.typeParams.isEmpty then none
  else match d.constructors with
    | [c] =>
      if c.fields == List.replicate 8 .field then some { enumName := nm, mkCtor := c.name }
      else none
    | _ => none

/-- Strict `[Field; 8]` or 8-`Field` `DigestWordsDesc` representation (NEVER `Obj`). -/
inductive Words8RepKind where
  | array8
  | digestStruct (d : DigestWordsDesc)
  deriving BEq, DecidableEq, Repr, Inhabited

def findWords8RepKind (enums : List Aiur.Generic.EnumDecl) (ty : Lower.Ty) :
    Option Words8RepKind :=
  if ty == .array .field 8 then some .array8
  else (findDigestWordsDesc enums ty).map .digestStruct

/-- Strict 1-ctor TagN / U64LE result struct (4 fields `(ok, lo, hi, rest)` or
5 fields `(ok, flag, lo, hi, rest)` — all numeric fields strictly `.field`, NEVER `Obj`). -/
structure ParseTagNDesc where
  enumName : String
  mkCtor : String
  hasFlag : Bool
  okKind : BoolRepKind
  restKind : StreamRepKind
  deriving BEq, DecidableEq, Repr, Inhabited

def findParseTagNDesc (enums : List Aiur.Generic.EnumDecl) (ty : Lower.Ty) :
    Option ParseTagNDesc := do
  let .named nm [] := ty | none
  let d ← enums.find? (·.name == nm)
  if !d.typeParams.isEmpty then none
  else match d.constructors with
    | [c] =>
      match c.fields with
      | [tOk, .field, .field, tRest] => do
        let okKind ← findBoolRepKind enums tOk
        let restKind ← findStreamRepKind enums tRest
        some { enumName := nm, mkCtor := c.name, hasFlag := false, okKind, restKind }
      | [tOk, .field, .field, .field, tRest] => do
        let okKind ← findBoolRepKind enums tOk
        let restKind ← findStreamRepKind enums tRest
        some { enumName := nm, mkCtor := c.name, hasFlag := true, okKind, restKind }
      | _ => none
    | _ => none

/-- Strict 1-ctor 3-field `ParseAddrWords` result struct `(ok, addr, rest)` (NEVER `Obj`). -/
structure ParseAddrWordsDesc where
  enumName : String
  mkCtor : String
  okKind : BoolRepKind
  wordsKind : Words8RepKind
  restKind : StreamRepKind
  deriving BEq, DecidableEq, Repr, Inhabited

def findParseAddrWordsDesc (enums : List Aiur.Generic.EnumDecl) (ty : Lower.Ty) :
    Option ParseAddrWordsDesc := do
  let .named nm [] := ty | none
  let d ← enums.find? (·.name == nm)
  if !d.typeParams.isEmpty then none
  else match d.constructors with
    | [c] =>
      match c.fields with
      | [tOk, tWords, tRest] => do
        let okKind ← findBoolRepKind enums tOk
        let wordsKind ← findWords8RepKind enums tWords
        let restKind ← findStreamRepKind enums tRest
        some { enumName := nm, mkCtor := c.name, okKind, wordsKind, restKind }
      | _ => none
    | _ => none

/-- Strict 1-ctor 3-field `ParseBytes` result struct `(ok, bytes, rest)` (NEVER `Obj`). -/
structure ParseBytesDesc where
  enumName : String
  mkCtor : String
  okKind : BoolRepKind
  sliceKind : StreamRepKind
  restKind : StreamRepKind
  deriving BEq, DecidableEq, Repr, Inhabited

def findParseBytesDesc (enums : List Aiur.Generic.EnumDecl) (ty : Lower.Ty) :
    Option ParseBytesDesc := do
  let .named nm [] := ty | none
  let d ← enums.find? (·.name == nm)
  if !d.typeParams.isEmpty then none
  else match d.constructors with
    | [c] =>
      match c.fields with
      | [tOk, tSlice, tRest] => do
        let okKind ← findBoolRepKind enums tOk
        let sliceKind ← findStreamRepKind enums tSlice
        let restKind ← findStreamRepKind enums tRest
        some { enumName := nm, mkCtor := c.name, okKind, sliceKind, restKind }
      | _ => none
    | _ => none

/-- Strict 1-ctor 2-field `SkipRes` result struct `(ok, rest)` (NEVER `Obj`). -/
structure SkipResDesc where
  enumName : String
  mkCtor : String
  okKind : BoolRepKind
  restKind : StreamRepKind
  deriving BEq, DecidableEq, Repr, Inhabited

def findSkipResDesc (enums : List Aiur.Generic.EnumDecl) (ty : Lower.Ty) :
    Option SkipResDesc := do
  let .named nm [] := ty | none
  let d ← enums.find? (·.name == nm)
  if !d.typeParams.isEmpty then none
  else match d.constructors with
    | [c] =>
      match c.fields with
      | [tOk, tRest] => do
        let okKind ← findBoolRepKind enums tOk
        let restKind ← findStreamRepKind enums tRest
        some { enumName := nm, mkCtor := c.name, okKind, restKind }
      | _ => none
    | _ => none

/-! ### Self-Contained `DataByteList` ↔ `Bytes::Stream` Recursive Adapters & Operational Soundness -/

def codecDataByteListToStreamName (d : MonoByteListDesc) : String :=
  "_codec_" ++ d.enumName ++ "_to_stream"

def codecStreamToDataByteListName (d : MonoByteListDesc) : String :=
  "_codec_stream_to_" ++ d.enumName

/-- Body of `Prog::_codec_<D>_to_stream(xs: D) -> Bytes::Stream`:
converts a monomorphic `DataByteList` into a checked `Bytes::Stream`, validating every byte `< 256`
via `UInt8::from_field`. Parameterized by `byteTy` (`u8Ty` in source, `.field` after elaboration). -/
def codecDataByteListToStreamBody (d : MonoByteListDesc) (byteTy : Lower.Ty := u8Ty) : Expr :=
  matchE (vE "xs")
    [(.construct (.named d.enumName []) d.nilCtor [],
      .store (.construct "Lists::Node" (some [byteTy]) "Nil" [])),
     (.construct (.named d.enumName []) d.consCtor [.bind "b", .bind "rest"],
      .store (.construct "Lists::Node" (some [byteTy]) "Cons"
        [callE "UInt8::from_field" [vE "b"],
         callE (codecDataByteListToStreamName d) [.load (vE "rest")]]))]

def codecDataByteListToStreamFn (d : MonoByteListDesc) : Fn :=
  { name := codecDataByteListToStreamName d
    params := [("xs", .named d.enumName [])]
    result := byteStreamTy
    isInline := false
    body := codecDataByteListToStreamBody d u8Ty }

/-- Body of `Prog::_codec_stream_to_<D>(s: Bytes::Stream) -> D`:
converts a `Bytes::Stream` into a monomorphic `DataByteList`. -/
def codecStreamToDataByteListBody (d : MonoByteListDesc) (byteTy : Lower.Ty := u8Ty) : Expr :=
  matchE (.load (vE "s"))
    [(.construct (.named "Lists::Node" [byteTy]) "Nil" [],
      .construct d.enumName (some []) d.nilCtor []),
     (.construct (.named "Lists::Node" [byteTy]) "Cons" [.bind "b", .bind "rest"],
      .construct d.enumName (some []) d.consCtor
        [callE "UInt8::to_field" [vE "b"],
         .store (callE (codecStreamToDataByteListName d) [vE "rest"])])]

def codecStreamToDataByteListFn (d : MonoByteListDesc) : Fn :=
  { name := codecStreamToDataByteListName d
    params := [("s", byteStreamTy)]
    result := .named d.enumName []
    isInline := false
    body := codecStreamToDataByteListBody d u8Ty }

private def adapterTemplates? (enums : List Aiur.Generic.EnumDecl) (name : String) : Option (Fn × Fn) :=
  if !name.startsWith "_codec_" then none else
    enums.findSome? fun ed => do
      let d ← findMonoByteListDesc [ed] (.named ed.name [])
      if name == codecDataByteListToStreamName d then
        let source := codecDataByteListToStreamFn d
        return (source, { source with body := codecDataByteListToStreamBody d .field })
      if name == codecStreamToDataByteListName d then
        let source := codecStreamToDataByteListFn d
        return (source, { source with body := codecStreamToDataByteListBody d .field })
      none

/-- Module typechecking requires `Lists::Node[UInt8::U8]` while elaboration resolves its byte
argument to `Field`. Match both full templates before using the elaborated adapter contract. -/
def expectedPreparedFn? (enums : List Aiur.Generic.EnumDecl) (f : Fn) : Option Fn :=
  match adapterTemplates? enums f.name with
  | some (source, prepared) => if f == source then some prepared else none
  | none => some f

def checkPreparedFunction {F : Type} [Field F] [DecidableEq F] (s : Aiur.Generic.Source F)
    (enums : List Aiur.Generic.EnumDecl) (f : Fn) : Bool :=
  (expectedPreparedFn? enums f).any (World.checkFunction s)

theorem checkPreparedFunction_sound {F : Type} [Field F] [DecidableEq F] {s : Aiur.Generic.Source F}
    {enums : List Aiur.Generic.EnumDecl} {f : Fn} (h : checkPreparedFunction s enums f = true) :
    ∃ prepared, expectedPreparedFn? enums f = some prepared ∧ World.checkFunction s prepared = true := by
  cases he : expectedPreparedFn? enums f with
  | none => simp [checkPreparedFunction, he] at h
  | some prepared => exact ⟨prepared, rfl, by simpa [checkPreparedFunction, he] using h⟩

theorem isPlainExpr_codecDataByteListToStreamBody (d : MonoByteListDesc) (byteTy : Lower.Ty) :
    isPlainExpr (codecDataByteListToStreamBody d byteTy) = true := rfl

theorem isPlainExpr_codecStreamToDataByteListBody (d : MonoByteListDesc) (byteTy : Lower.Ty) :
    isPlainExpr (codecStreamToDataByteListBody d byteTy) = true := rfl


/-! ## Section 3: Lowering Pass, Adapter Demand, Schedule Resolver/Validator & Plainness Proofs -/

/-- Direct canonical zero-copy `IxCodec` call expression for `op` when `xs.length == op.arity`. -/
def codecPrimOpExpr (op : CodecPrimOp) (xs : List Expr) : Option Expr :=
  if xs.length == op.arity then some (callE op.qualifiedCall xs) else none

/-- Convert `MonoByteListDesc` to the matching `WitnessIO.DataByteListDesc`. -/
def MonoByteListDesc.toWitnessIO (d : MonoByteListDesc) : WitnessIO.DataByteListDesc :=
  { enumName := d.enumName, nilCtor := d.nilCtor, consCtor := d.consCtor }

private def unwrapStreamE (k : StreamRepKind) (varNm : String) (useIxvm : Bool := false) : Expr :=
  match k with
  | .byteStream => vE varNm
  | .dataByteList d =>
    callE (if useIxvm then WitnessIO.dataByteListToStreamName d.toWitnessIO
           else codecDataByteListToStreamName d) [vE varNm]

private def wrapStreamE (k : StreamRepKind) (e : Expr) (useIxvm : Bool := false) : Expr :=
  match k with
  | .byteStream => e
  | .dataByteList d =>
    callE (if useIxvm then WitnessIO.streamToDataByteListName d.toWitnessIO
           else codecStreamToDataByteListName d) [e]

private def wrapBoolE (k : BoolRepKind) (e : Expr) : Expr :=
  match k with
  | .field => e
  | .boolEnum bd =>
    matchE e
      [(.literal 0, .construct bd.enumName (some []) bd.falseCtor []),
       (.wildcard, .construct bd.enumName (some []) bd.trueCtor [])]

private def wrapWords8E (k : Words8RepKind) (wsVar : String) : Expr :=
  match k with
  | .array8 => vE wsVar
  | .digestStruct dd =>
    letE "_c_w0" (.index (vE wsVar) 0) <|
    letE "_c_w1" (.index (vE wsVar) 1) <|
    letE "_c_w2" (.index (vE wsVar) 2) <|
    letE "_c_w3" (.index (vE wsVar) 3) <|
    letE "_c_w4" (.index (vE wsVar) 4) <|
    letE "_c_w5" (.index (vE wsVar) 5) <|
    letE "_c_w6" (.index (vE wsVar) 6) <|
    letE "_c_w7" (.index (vE wsVar) 7) <|
    .construct dd.enumName (some []) dd.mkCtor
      [vE "_c_w0", vE "_c_w1", vE "_c_w2", vE "_c_w3",
       vE "_c_w4", vE "_c_w5", vE "_c_w6", vE "_c_w7"]

private def streamAdaptersIn (useIxvm : Bool := false) : StreamRepKind → List Fn
  | .byteStream => []
  | .dataByteList d =>
    [if useIxvm then WitnessIO.dataByteListToStreamFn d.toWitnessIO
     else codecDataByteListToStreamFn d]

private def streamAdaptersOut (useIxvm : Bool := false) : StreamRepKind → List Fn
  | .byteStream => []
  | .dataByteList d =>
    [if useIxvm then WitnessIO.streamToDataByteListFn d.toWitnessIO
     else codecStreamToDataByteListFn d]

/-- Strictly monomorphic adapted function body for `op` against `enums` (supporting both
zero-copy `Bytes::Stream` and `DataByteList` pre-elim, NEVER `Rep.obj`). -/
def codecPrimAdaptedBody (enums : List Aiur.Generic.EnumDecl) (splitTagToU32 : Bool)
    (op : CodecPrimOp) (params : List (String × Lower.Ty)) (resultTy : Lower.Ty)
    (useIxvmStreamAdapters : Bool := false) : Option Expr :=
  match op, params with
  | .readTag0, [(ps, ts)] => do
    let sk ← findStreamRepKind enums ts
    let sE := unwrapStreamE sk ps useIxvmStreamAdapters
    if resultTy == op.canonicalResultTy then
      some (callE op.qualifiedCall [sE])
    else do
      let td ← findParseTagNDesc enums resultTy
      let mkOut (loVar hiVar : String) : Expr :=
        letE "_c_ok_b" (wrapBoolE td.okKind (vE "_c_ok")) <|
        letE "_c_rest_w" (wrapStreamE td.restKind (vE "_c_rest") useIxvmStreamAdapters) <|
        if td.hasFlag then
          letE "_c_fl0" (litE 0) <|
          .construct td.enumName (some []) td.mkCtor
            [vE "_c_ok_b", vE "_c_fl0", vE loVar, vE hiVar, vE "_c_rest_w"]
        else
          .construct td.enumName (some []) td.mkCtor
            [vE "_c_ok_b", vE loVar, vE hiVar, vE "_c_rest_w"]
      let body :=
        if splitTagToU32 then
          .letValue (.tuple [.bind "_c_lo32", .bind "_c_hi32"])
            (callE "IxCodec::split_56_8_to_32_32" [vE "_c_lo", vE "_c_hi"])
            (mkOut "_c_lo32" "_c_hi32")
        else mkOut "_c_lo" "_c_hi"
      some (.letValue (.tuple [.bind "_c_ok", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
        (callE op.qualifiedCall [sE]) body)
  | .readU64Le, [(pn, tn), (ps, ts)] => do
    if tn != .field then none
    let sk ← findStreamRepKind enums ts
    let sE := unwrapStreamE sk ps useIxvmStreamAdapters
    if resultTy == op.canonicalResultTy then
      some (callE op.qualifiedCall [vE pn, sE])
    else do
      let td ← findParseTagNDesc enums resultTy
      let mkOut (loVar hiVar : String) : Expr :=
        letE "_c_ok_b" (wrapBoolE td.okKind (vE "_c_ok")) <|
        letE "_c_rest_w" (wrapStreamE td.restKind (vE "_c_rest") useIxvmStreamAdapters) <|
        if td.hasFlag then
          letE "_c_fl0" (litE 0) <|
          .construct td.enumName (some []) td.mkCtor
            [vE "_c_ok_b", vE "_c_fl0", vE loVar, vE hiVar, vE "_c_rest_w"]
        else
          .construct td.enumName (some []) td.mkCtor
            [vE "_c_ok_b", vE loVar, vE hiVar, vE "_c_rest_w"]
      let body :=
        if splitTagToU32 then
          .letValue (.tuple [.bind "_c_lo32", .bind "_c_hi32"])
            (callE "IxCodec::split_56_8_to_32_32" [vE "_c_lo", vE "_c_hi"])
            (mkOut "_c_lo32" "_c_hi32")
        else mkOut "_c_lo" "_c_hi"
      some (.letValue (.tuple [.bind "_c_ok", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
        (callE op.qualifiedCall [vE pn, sE]) body)
  | .readTag2, [(ps, ts)] | .readTag4, [(ps, ts)] => do
    let sk ← findStreamRepKind enums ts
    let sE := unwrapStreamE sk ps useIxvmStreamAdapters
    if resultTy == op.canonicalResultTy then
      some (callE op.qualifiedCall [sE])
    else do
      let td ← findParseTagNDesc enums resultTy
      if !td.hasFlag then none
      let mkOut (loVar hiVar : String) : Expr :=
        letE "_c_ok_b" (wrapBoolE td.okKind (vE "_c_ok")) <|
        letE "_c_rest_w" (wrapStreamE td.restKind (vE "_c_rest") useIxvmStreamAdapters) <|
        .construct td.enumName (some []) td.mkCtor
          [vE "_c_ok_b", vE "_c_flag", vE loVar, vE hiVar, vE "_c_rest_w"]
      let body :=
        if splitTagToU32 then
          .letValue (.tuple [.bind "_c_lo32", .bind "_c_hi32"])
            (callE "IxCodec::split_56_8_to_32_32" [vE "_c_lo", vE "_c_hi"])
            (mkOut "_c_lo32" "_c_hi32")
        else mkOut "_c_lo" "_c_hi"
      some (.letValue
        (.tuple [.bind "_c_ok", .bind "_c_flag", .bind "_c_lo", .bind "_c_hi", .bind "_c_rest"])
        (callE op.qualifiedCall [sE]) body)
  | .readAddr32, [(ps, ts)] => do
    let sk ← findStreamRepKind enums ts
    let sE := unwrapStreamE sk ps useIxvmStreamAdapters
    if resultTy == op.canonicalResultTy then
      some (callE op.qualifiedCall [sE])
    else do
      let ad ← findParseAddrWordsDesc enums resultTy
      some (.letValue (.tuple [.bind "_c_ok", .bind "_c_ws", .bind "_c_rest"])
        (callE op.qualifiedCall [sE]) <|
        letE "_c_ok_b" (wrapBoolE ad.okKind (vE "_c_ok")) <|
        letE "_c_ws_w" (wrapWords8E ad.wordsKind "_c_ws") <|
        letE "_c_rest_w" (wrapStreamE ad.restKind (vE "_c_rest") useIxvmStreamAdapters) <|
        .construct ad.enumName (some []) ad.mkCtor
          [vE "_c_ok_b", vE "_c_ws_w", vE "_c_rest_w"])
  | .readBytesSlice, [(pn, tn), (ps, ts)] => do
    if tn != .field then none
    let sk ← findStreamRepKind enums ts
    let sE := unwrapStreamE sk ps useIxvmStreamAdapters
    if resultTy == op.canonicalResultTy then
      some (callE op.qualifiedCall [vE pn, sE])
    else do
      let bd ← findParseBytesDesc enums resultTy
      some (.letValue (.tuple [.bind "_c_ok", .bind "_c_sl", .bind "_c_rest"])
        (callE op.qualifiedCall [vE pn, sE]) <|
        letE "_c_ok_b" (wrapBoolE bd.okKind (vE "_c_ok")) <|
        letE "_c_sl_w" (wrapStreamE bd.sliceKind (vE "_c_sl") useIxvmStreamAdapters) <|
        letE "_c_rest_w" (wrapStreamE bd.restKind (vE "_c_rest") useIxvmStreamAdapters) <|
        .construct bd.enumName (some []) bd.mkCtor
          [vE "_c_ok_b", vE "_c_sl_w", vE "_c_rest_w"])
  | .skipBytesN, [(pn, tn), (ps, ts)] => do
    if tn != .field then none
    let sk ← findStreamRepKind enums ts
    let sE := unwrapStreamE sk ps useIxvmStreamAdapters
    if resultTy == op.canonicalResultTy then
      some (callE op.qualifiedCall [vE pn, sE])
    else do
      let sd ← findSkipResDesc enums resultTy
      some (.letValue (.tuple [.bind "_c_ok", .bind "_c_rest"])
        (callE op.qualifiedCall [vE pn, sE]) <|
        letE "_c_ok_b" (wrapBoolE sd.okKind (vE "_c_ok")) <|
        letE "_c_rest_w" (wrapStreamE sd.restKind (vE "_c_rest") useIxvmStreamAdapters) <|
        .construct sd.enumName (some []) sd.mkCtor
          [vE "_c_ok_b", vE "_c_rest_w"])
  | .writeU32Le, [(pw, tw), (pt, tt)] | .writeTag0, [(pw, tw), (pt, tt)] => do
    if tw != .field then none
    let skIn ← findStreamRepKind enums tt
    let skOut ← findStreamRepKind enums resultTy
    some (wrapStreamE skOut
      (callE op.qualifiedCall [vE pw, unwrapStreamE skIn pt useIxvmStreamAdapters])
      useIxvmStreamAdapters)
  | .writeTag4, [(pf, tf), (pv, tv), (pt, tt)] => do
    if tf != .field || tv != .field then none
    let skIn ← findStreamRepKind enums tt
    let skOut ← findStreamRepKind enums resultTy
    some (wrapStreamE skOut
      (callE op.qualifiedCall [vE pf, vE pv, unwrapStreamE skIn pt useIxvmStreamAdapters])
      useIxvmStreamAdapters)
  | _, _ => none

/-- Unified function-body lowering for a `CodecPrimOp`:
1. Direct canonical zero-copy `Bytes::Stream` ABI,
2. Monomorphic adapted `Bytes::Stream` / `DataByteList` / struct ABI when `!enums.isEmpty`
   (strictly rejecting `Rep.obj` / `Lower.objTy`). -/
def codecPrimOpBody (op : CodecPrimOp) (params : List (String × Lower.Ty))
    (resultTy : Lower.Ty) (enums : List Aiur.Generic.EnumDecl := [])
    (splitTagToU32 : Bool := false) (useIxvmStreamAdapters : Bool := false) : Option Expr :=
  if params.map Prod.snd == op.canonicalParamTys && resultTy == op.canonicalResultTy then
    some (callE op.qualifiedCall (params.map fun p => vE p.1))
  else if !enums.isEmpty then
    codecPrimAdaptedBody enums splitTagToU32 op params resultTy useIxvmStreamAdapters
  else none

/-- Local call-site rewriter for bound `CodecPrimOp`s (inlines only canonical zero-copy bindings). -/
def lowerCodecPrimCall (bindings : List CodecPrimBinding) (inlineOps : Bool)
    (nm : String) (targs : Option (List Lower.Ty)) (xs' : List Expr) : Expr :=
  if inlineOps && targs == some [] then
    match bindings.find? (·.fnName == nm) with
    | some b =>
      if !b.canInline then .call nm targs xs'
      else (codecPrimOpExpr b.op xs').getD (.call nm targs xs')
    | none => .call nm targs xs'
  else .call nm targs xs'

mutual

/-- Strictly structural bottom-up `IxCodec` intrinsic expression rewriter. -/
def lowerCodecPrimExpr (bindings : List CodecPrimBinding) (inlineOps : Bool) : Expr → Expr
  | .call nm targs xs =>
    lowerCodecPrimCall bindings inlineOps nm targs (lowerCodecPrimExprList bindings inlineOps xs)
  | .tuple xs => .tuple (lowerCodecPrimExprList bindings inlineOps xs)
  | .array xs => .array (lowerCodecPrimExprList bindings inlineOps xs)
  | .construct ty targs nm xs =>
    .construct ty targs nm (lowerCodecPrimExprList bindings inlineOps xs)
  | .constructAs ty targs nm xs =>
    .constructAs ty targs nm (lowerCodecPrimExprList bindings inlineOps xs)
  | .record ty fs => .record ty (lowerCodecPrimExprList bindings inlineOps fs)
  | .update ty fs => .update ty (lowerCodecPrimExprList bindings inlineOps fs)
  | .builtin op xs => .builtin op (lowerCodecPrimExprList bindings inlineOps xs)
  | .repeat x n => .repeat (lowerCodecPrimExpr bindings inlineOps x) n
  | .index x i => .index (lowerCodecPrimExpr bindings inlineOps x) i
  | .slice x a b => .slice (lowerCodecPrimExpr bindings inlineOps x) a b
  | .member x f => .member (lowerCodecPrimExpr bindings inlineOps x) f
  | .project x i => .project (lowerCodecPrimExpr bindings inlineOps x) i
  | .store x => .store (lowerCodecPrimExpr bindings inlineOps x)
  | .load x => .load (lowerCodecPrimExpr bindings inlineOps x)
  | .hint ty x ch => .hint ty (lowerCodecPrimExpr bindings inlineOps x) ch
  | .neg x => .neg (lowerCodecPrimExpr bindings inlineOps x)
  | .binary op x y =>
    .binary op (lowerCodecPrimExpr bindings inlineOps x)
      (lowerCodecPrimExpr bindings inlineOps y)
  | .letValue p x b =>
    .letValue p (lowerCodecPrimExpr bindings inlineOps x)
      (lowerCodecPrimExpr bindings inlineOps b)
  | .matchValue s arms =>
    .matchValue (lowerCodecPrimExpr bindings inlineOps s)
      (lowerCodecPrimArms bindings inlineOps arms)
  | .literal n => .literal n
  | .var x => .var x
  | .global nm targs => .global nm targs
  | .control c e => .control c e

def lowerCodecPrimExprList (bindings : List CodecPrimBinding) (inlineOps : Bool) :
    List Expr → List Expr
  | [] => []
  | x :: xs =>
    lowerCodecPrimExpr bindings inlineOps x :: lowerCodecPrimExprList bindings inlineOps xs

def lowerCodecPrimArms (bindings : List CodecPrimBinding) (inlineOps : Bool) :
    List (Pat × Expr) → List (Pat × Expr)
  | [] => []
  | (p, b) :: rest =>
    (p, lowerCodecPrimExpr bindings inlineOps b) :: lowerCodecPrimArms bindings inlineOps rest

end

/-- Lower a single `Lower.Fn` under `bindings`.
Every replaced `CodecPrim` wrapper (canonical or monomorphic enum-adapted) is marked
`isInline := true` so `InlineFuse` (and Aiur) inlines the thin wrapper at call sites,
beta-folds its intermediate result struct, and eliminates duplicate wrapper rows, while
`b.canInline` continues to gate direct call-site substitution in `lowerCodecPrimCall`. -/
def lowerCodecPrimFn (bindings : List CodecPrimBinding) (inlineOps : Bool) (f : Fn)
    (enums : List Aiur.Generic.EnumDecl := []) (splitTagToU32 : Bool := false)
    (useIxvmStreamAdapters : Bool := false) : Fn :=
  match bindings.find? (·.fnName == f.name) with
  | some b =>
    if f.typeParams.isEmpty then
      match codecPrimOpBody b.op f.params f.result enums splitTagToU32 useIxvmStreamAdapters with
      | some body' => { f with body := body', isInline := true }
      | none => { f with body := lowerCodecPrimExpr bindings inlineOps f.body }
    else
      { f with body := lowerCodecPrimExpr bindings inlineOps f.body }
  | none =>
    { f with body := lowerCodecPrimExpr bindings inlineOps f.body }

/-- Adapter helper functions demanded by a single bound `CodecPrim` function against `enums`. -/
def adaptersForCodecPrimFn (enums : List Aiur.Generic.EnumDecl) (b : CodecPrimBinding)
    (f : Fn) (useIxvmStreamAdapters : Bool := false) : List Fn :=
  if enums.isEmpty || !f.typeParams.isEmpty then []
  else if f.params.map Prod.snd == b.op.canonicalParamTys && f.result == b.op.canonicalResultTy then []
  else
    match b.op, f.params with
    | .readTag0, [(_, ts)] =>
      let inA := match findStreamRepKind enums ts with | some k => streamAdaptersIn useIxvmStreamAdapters k | none => []
      let outA := match findParseTagNDesc enums f.result with
        | some td => streamAdaptersOut useIxvmStreamAdapters td.restKind
        | none => []
      inA ++ outA
    | .readU64Le, [(_, tn), (_, ts)] =>
      if tn != .field then []
      else
        let inA := match findStreamRepKind enums ts with | some k => streamAdaptersIn useIxvmStreamAdapters k | none => []
        let outA := match findParseTagNDesc enums f.result with
          | some td => streamAdaptersOut useIxvmStreamAdapters td.restKind
          | none => []
        inA ++ outA
    | .readTag2, [(_, ts)] | .readTag4, [(_, ts)] =>
      let inA := match findStreamRepKind enums ts with | some k => streamAdaptersIn useIxvmStreamAdapters k | none => []
      let outA := match findParseTagNDesc enums f.result with
        | some td => if td.hasFlag then streamAdaptersOut useIxvmStreamAdapters td.restKind else []
        | none => []
      inA ++ outA
    | .readAddr32, [(_, ts)] =>
      let inA := match findStreamRepKind enums ts with | some k => streamAdaptersIn useIxvmStreamAdapters k | none => []
      let outA := match findParseAddrWordsDesc enums f.result with
        | some ad => streamAdaptersOut useIxvmStreamAdapters ad.restKind
        | none => []
      inA ++ outA
    | .readBytesSlice, [(_, tn), (_, ts)] =>
      if tn != .field then []
      else
        let inA := match findStreamRepKind enums ts with | some k => streamAdaptersIn useIxvmStreamAdapters k | none => []
        let outA := match findParseBytesDesc enums f.result with
          | some bd => streamAdaptersOut useIxvmStreamAdapters bd.sliceKind ++ streamAdaptersOut useIxvmStreamAdapters bd.restKind
          | none => []
        inA ++ outA
    | .skipBytesN, [(_, tn), (_, ts)] =>
      if tn != .field then []
      else
        let inA := match findStreamRepKind enums ts with | some k => streamAdaptersIn useIxvmStreamAdapters k | none => []
        let outA := match findSkipResDesc enums f.result with
          | some sd => streamAdaptersOut useIxvmStreamAdapters sd.restKind
          | none => []
        inA ++ outA
    | .writeU32Le, [(_, tw), (_, tt)] | .writeTag0, [(_, tw), (_, tt)] =>
      if tw != .field then []
      else
        let inA := match findStreamRepKind enums tt with | some k => streamAdaptersIn useIxvmStreamAdapters k | none => []
        let outA := match findStreamRepKind enums f.result with | some k => streamAdaptersOut useIxvmStreamAdapters k | none => []
        inA ++ outA
    | .writeTag4, [(_, tf), (_, tv), (_, tt)] =>
      if tf != .field || tv != .field then []
      else
        let inA := match findStreamRepKind enums tt with | some k => streamAdaptersIn useIxvmStreamAdapters k | none => []
        let outA := match findStreamRepKind enums f.result with | some k => streamAdaptersOut useIxvmStreamAdapters k | none => []
        inA ++ outA
    | _, _ => []

private def dedupFnsByName : List Fn → List String → List Fn
  | [], _ => []
  | f :: rest, seen =>
    if seen.contains f.name then dedupFnsByName rest seen
    else f :: dedupFnsByName rest (f.name :: seen)

private theorem mem_dedupFnsByName {xs : List Fn} {seen : List String} {g : Fn}
    (h : g ∈ dedupFnsByName xs seen) : g ∈ xs := by
  induction xs generalizing seen with
  | nil => cases h
  | cons f rest ih =>
    unfold dedupFnsByName at h
    split at h
    · exact List.mem_cons_of_mem _ (ih h)
    · rcases List.mem_cons.mp h with rfl | hm
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hm)

/-- Collect deduplicated monomorphic `DataByteList` ↔ `Bytes::Stream` adapter functions demanded by `active`. -/
def demandedCodecPrimAdapters (enums : List Aiur.Generic.EnumDecl)
    (active : List CodecPrimBinding) (fns : List Fn)
    (useIxvmStreamAdapters : Bool := false) : List Fn :=
  let raw := fns.flatMap fun f =>
    match active.find? (·.fnName == f.name) with
    | some b => adaptersForCodecPrimFn enums b f useIxvmStreamAdapters
    | none => []
  let existing := fns.map (·.name)
  dedupFnsByName raw existing

/-- Core `IxCodec` intrinsic lowering pass (without pruning). -/
def lowerCodecPrimOpsCore (cfg : CodecPrimConfig) (fns : List Fn) : List Fn :=
  let active := activeCodecPrimBindings cfg
  if active.isEmpty then fns
  else
    let lowered := fns.map fun f =>
      lowerCodecPrimFn active cfg.inlineOps f cfg.enums cfg.splitTagToU32 cfg.useIxvmStreamAdapters
    let adapters := demandedCodecPrimAdapters cfg.enums active fns cfg.useIxvmStreamAdapters
    lowered ++ adapters

/-- Full `IxCodec` intrinsic lowering pass with optional `InlineFuse.pruneUnreachable`. -/
def lowerCodecPrimOps (cfg : CodecPrimConfig) (fns : List Fn) : List Fn :=
  let fns' := lowerCodecPrimOpsCore cfg fns
  match cfg.pruneRoots with
  | some roots => pruneUnreachable roots fns'
  | none => fns'

/-- Apply `lowerCodecPrimOps` to a `TypedLower.LoweredProgram` and recompute its minimal `TableTier`. -/
def lowerCodecPrimProgram (cfg : CodecPrimConfig) (lp : LoweredProgram) : LoweredProgram :=
  let cfg' := if cfg.enums.isEmpty then { cfg with enums := lp.program.enums } else cfg
  let fns' := lowerCodecPrimOps cfg' lp.program.functions
  let tier' := FieldLower.computeTier fns'
  { lp with
    program := { lp.program with functions := fns' }
    tier := tier' }

private def gkeySourceCId? : IxCC.Key.GKey → Option IxCC.Src.CId
  | .const c _ | .byName c _ => some c
  | .spec g _ | .worker g _ | .entry g _ => gkeySourceCId? g
  | .recStar _ _ | .wrapper _ _ | .lam _ _ | .dispatch _ => none

private def funAddress? (src : IxCC.Src.Program) (fd : IxCC.Fir.Fun) :
    Option IxCC.Ixon.Address :=
  (gkeySourceCId? fd.key).bind fun cid => (src.entry? cid).map (·.addr)

/-- Resolve all `@[circuit_intrinsic "ixvm.codec.*"]` directives from a resolved
`Schedule.CircuitSchedule` into concrete `CodecPrimBinding`s against `fns` and `enums`.
Only canonical zero-copy `Bytes::Stream` bindings are marked `canInline := true`. -/
def resolveCodecPrimBindings (src : IxCC.Src.Program) (P : IxCC.Fir.Program)
    (resolvedSched : Schedule.CircuitSchedule) (fns : List Fn)
    (enums : List Aiur.Generic.EnumDecl := []) (splitTagToU32 : Bool := false)
    (useIxvmStreamAdapters : Bool := false) :
    List CodecPrimBinding :=
  P.funList.filterMap fun (fid, fd) => do
    let fs := resolvedSched.forFun fid (funAddress? src fd)
    let intrName ← fs.intrinsic
    let op ← CodecPrimOp.ofIntrinsicName? intrName
    let nm := funName fid
    let fnDef ← fns.find? (·.name == nm)
    if !fnDef.typeParams.isEmpty then none
    else if (codecPrimOpBody op fnDef.params fnDef.result enums splitTagToU32 useIxvmStreamAdapters).isSome then
      let isCanonical :=
        fnDef.params.map Prod.snd == op.canonicalParamTys && fnDef.result == op.canonicalResultTy
      some { fnName := nm, op, canInline := isCanonical }
    else none

/-- Fail-closed validation: verify every reachable function carrying an enabled
`@[circuit_intrinsic "ixvm.codec.*"]` directive matched `codecPrimOpBody` (strictly rejecting `Rep.obj`). -/
def validateCodecPrimBindings (src : IxCC.Src.Program) (P : IxCC.Fir.Program)
    (resolvedSched : Schedule.CircuitSchedule) (fns : List Fn)
    (enums : List Aiur.Generic.EnumDecl)
    (enableVarint enableFixed enableSlice enableWrite : Bool := true)
    (splitTagToU32 : Bool := false)
    (useIxvmStreamAdapters : Bool := false) : Except String Unit := do
  for (fid, fd) in P.funList do
    let fs := resolvedSched.forFun fid (funAddress? src fd)
    if let some intrName := fs.intrinsic then
      if let some op := CodecPrimOp.ofIntrinsicName? intrName then
        let enabled := match op.family with
          | .varint => enableVarint
          | .fixed => enableFixed
          | .slice => enableSlice
          | .write => enableWrite
        if enabled then
          let nm := funName fid
          match fns.find? (·.name == nm) with
          | none =>
            throw s!"codec primitive intrinsic '{intrName}' on {nm}: lowered function missing"
          | some fnDef =>
            if !fnDef.typeParams.isEmpty ||
                (codecPrimOpBody op fnDef.params fnDef.result enums splitTagToU32 useIxvmStreamAdapters).isNone then
              throw s!"codec primitive intrinsic '{intrName}' on {nm} failed monomorphic signature match: \
                params={reprStr fnDef.params}, result={reprStr fnDef.result}"


/-! ## Section 4: Demand-Driven Deduplicated Multi-Field Linker & World Check -/

mutual

private def exprHasPrefix (pfx : String) : Expr → Bool
  | .call nm _ xs => nm.startsWith pfx || exprListHasPrefix pfx xs
  | .global nm _ => nm.startsWith pfx
  | .literal _ | .var _ | .control _ _ => false
  | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
  | .record _ xs | .update _ xs | .builtin _ xs => exprListHasPrefix pfx xs
  | .repeat x _ | .index x _ | .slice x _ _ | .member x _ | .project x _
  | .store x | .load x | .hint _ x _ | .neg x => exprHasPrefix pfx x
  | .letValue _ x b | .binary _ x b => exprHasPrefix pfx x || exprHasPrefix pfx b
  | .matchValue x arms => exprHasPrefix pfx x || armsHasPrefix pfx arms

private def exprListHasPrefix (pfx : String) : List Expr → Bool
  | [] => false
  | x :: xs => exprHasPrefix pfx x || exprListHasPrefix pfx xs

private def armsHasPrefix (pfx : String) : List (Pat × Expr) → Bool
  | [] => false
  | (_, b) :: rest => exprHasPrefix pfx b || armsHasPrefix pfx rest

end

mutual

private def tyHasPrefix (pfx : String) : Lower.Ty → Bool
  | .named nm args => nm.startsWith pfx || tyListHasPrefix pfx args
  | .tuple ts => tyListHasPrefix pfx ts
  | .array t _ | .ptr t => tyHasPrefix pfx t
  | _ => false

private def tyListHasPrefix (pfx : String) : List Lower.Ty → Bool
  | [] => false
  | t :: ts => tyHasPrefix pfx t || tyListHasPrefix pfx ts

end

private def fnHasPrefix (pfx : String) (f : Fn) : Bool :=
  exprHasPrefix pfx f.body ||
  tyHasPrefix pfx f.result ||
  f.params.any (fun p => tyHasPrefix pfx p.2)

/-- True iff any function in `fns` references `IxCodec::*`. -/
def usesCodecPrimLibrary (fns : List Fn) : Bool :=
  fns.any (fnHasPrefix "IxCodec::")

/-- Deduplicated `Aiur.Modules.Program Nat` composition extending
`CompressionIntrinsics.linkedProgramNat` with demand-linked `CodecPrimSpec.codecPrimModule`
(ZERO new tables, ZERO `UInt32`/`UInt64` forced when only `IxCodec` is demanded!). -/
def linkedProgramWithCodecPrimNat (cfg : LinkConfig) (lp : LoweredProgram)
    (forceCodecPrim : Bool := false) : Aiur.Modules.Program Nat :=
  let prog := match cfg.aliasSpec? with
    | some spec => spec.prog
    | none => lp.program
  let fns := prog.functions
  let needCodecPrim := forceCodecPrim || usesCodecPrimLibrary fns
  let needBlake3 := cfg.linkBlake3 || usesBlake3Library fns
  let needGoldilocks := cfg.emulateGoldilocks || usesGoldilocksLibrary fns
  let needStarkIO := cfg.witnessIO || usesStarkIOLibrary fns
  let needKzgIO := cfg.witnessIO || usesKzgIOLibrary fns
  let needIxvmIO := cfg.witnessIO || usesIxvmIOLibrary fns
  let needBytes := needCodecPrim || needBlake3 || needStarkIO || needKzgIO || needIxvmIO ||
    fns.any (fnHasPrefix "Bytes::")
  let needLists := needBytes || needCodecPrim || needBlake3 || needStarkIO || needKzgIO ||
    needIxvmIO || fns.any (fnHasPrefix "Lists::")
  let needU64 := lp.tier == .u64 || needBlake3
  let needU32 := lp.tier == .u32 || needU64 || needKzgIO || needIxvmIO
  let needU8 := needU32 || needGoldilocks || needBytes || needCodecPrim || needStarkIO || needIxvmIO
  let needU8Byte := lp.tier == .byte256
  let needFields := FieldLower.usesFieldsLibrary fns || needBlake3 || needGoldilocks
  let acc : Aiur.Modules.Program Nat := {}
  let acc := if needU8Byte then acc.append TypedLower.u8ByteModule else acc
  let acc := if needU8 then acc.append Aiur.Library.U8.source else acc
  let acc := if needU32 then acc.append Aiur.Library.U32.declarations else acc
  let acc := if needU64 then acc.append Aiur.Library.U64.declarations else acc
  let acc := if needLists then acc.append Aiur.Library.List.declarations else acc
  let acc := if needFields then acc.append Aiur.Library.Field.declarations else acc
  let acc := if needBytes then acc.append Aiur.Library.Bytes.declarations else acc
  let acc := if needBlake3 then acc.append Aiur.Library.Blake3.declarations else acc
  let acc := if needGoldilocks then
    acc.append (if cfg.emulateGoldilocks then Aiur.Library.Field.Goldilocks.Emulated.declarations
                else Aiur.Library.Field.Goldilocks.declarations)
    else acc
  let acc := if needStarkIO then acc.append WitnessIO.starkIOModule else acc
  let acc := if needKzgIO then acc.append WitnessIO.kzgIOModule else acc
  let acc := if needIxvmIO then acc.append WitnessIO.ixvmIOModule else acc
  let acc := if needCodecPrim then acc.append codecPrimModule else acc
  let progMod : Aiur.Modules.Program Nat :=
    { modules := [{ name := moduleName, body := .definitions { program := prog } }] }
  let acc := acc.append progMod
  match cfg.aliasSpec?.bind (·.extraModule?) with
  | some extraMod => acc.append { modules := [extraMod] }
  | none => acc

/-- Specialize `linkedProgramWithCodecPrimNat` over any prime field `F`
(Goldilocks, BN254 `Fr`, BLS12-381 `Fr`, or arbitrary `ZMod p`). -/
def linkedProgramWithCodecPrim (F : Type) [NatCast F] (cfg : LinkConfig)
    (lp : LoweredProgram) (forceCodecPrim : Bool := false) : Aiur.Modules.Program F :=
  (linkedProgramWithCodecPrimNat cfg lp forceCodecPrim).toField F

/-- Executable world check extending `CompressionIntrinsics.checkCompressionWorld` with
demand-gated `CodecPrimSpec.checkCodecPrimWorld`. -/
def checkCodecPrimLinkedWorld {F : Type} [Field F] [DecidableEq F]
    (s : Aiur.Generic.Source F) (lp : LoweredProgram)
    (aliasSpec? : Option AliasSpec := none) : Bool :=
  checkCompressionWorld s lp aliasSpec? &&
  (!usesCodecPrimLibrary lp.program.functions || checkCodecPrimWorld s)


end IxCC.AiurBackend.CodecPrimLink

namespace IxCC.AiurBackend.ContainerPrimLink

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.AiurBackend.Lower
  (Expr Pat Fn natLimit moduleName qualified qualifyName qualifyTy qualifyPat qualifyExpr
   qualifyPatF qualifyExprF hasDoubleColon
   isPlainExpr isPlainList isPlainArms isPlainExpr_qualifyExprF
   vE litE letE matchE callE funName entryName)
open IxCC.AiurBackend.TypedRep (Rep)
open IxCC.AiurBackend.TypedLower (LoweredProgram)
open IxCC.AiurBackend.InlineFuse (pruneUnreachable)
open IxCC.AiurBackend.CompressionIntrinsics
  (findDigestWordsSpec AliasSpec LinkConfig
   usesGoldilocksLibrary usesBlake3Library usesStarkIOLibrary usesKzgIOLibrary
   usesIxvmIOLibrary checkCompressionWorld)
open IxCC.AiurBackend.KernelPrimLink (usesKernelPrimLibrary checkKernelPrimLinkedWorld)
open IxCC.AiurBackend.ContainerPrimSpec
  (addrRefTy idx16NodeEnum addrBucketEnum radixNodeEnum genericFnSym
   containerPrimModule checkContainerPrimWorld)

/-! ## Section 1: Verified Container Primitive Taxonomy & Monomorphic Value-Rep Guard -/

/-- Fail-closed 1-column monomorphic value-representation guard.
Accepts `Field`, any pointer `&D<id>` to a concrete non-`Obj` nominal enum (with zero type
parameters), and `&[Field; 32]`. Strictly rejects `Obj`, `Prog::Obj`, `&Obj`, `&Prog::Obj`,
unbound type parameters, multi-column aggregates, and any value type mentioning the opaque
`UInt8::U8` (`Bytes::Stream`, `Bytes::AddressRef`, `&[UInt8::U8; 32]`): `Aiur.Modules.prepare`
erases opaque types inside stored bodies, so an explicit `UInt8::U8` type argument could never
pass `World.checkFunctions`. -/
def isMonoValTy : Lower.Ty → Bool
  | .field => true
  | .ptr (.named nm []) => nm != "Obj" && nm != "Prog::Obj"
  | .ptr (.array .field 32) => true
  | _ => false

theorem isMonoValTy_qualifyTy {ty : Lower.Ty} (h : isMonoValTy ty = true) :
    isMonoValTy (qualifyTy ty) = true := by
  unfold isMonoValTy at h
  split at h
  · simp [qualifyTy, isMonoValTy]
  · next nm =>
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    simp only [qualifyTy, List.map_nil, isMonoValTy, Bool.and_eq_true, bne_iff_ne, ne_eq]
    unfold qualifyName
    split
    · exact h
    · refine ⟨?_, ?_⟩
      · intro heq
        simp only [qualified, moduleName] at heq
        have hch := congrArg (fun s => s.toList.head?) heq
        simp [String.toList_append] at hch
      · intro heq
        simp only [qualified, moduleName] at heq
        have hnm : nm = "Obj" := by
          have hlist := congrArg String.toList heq
          simp only [String.toList_append] at hlist
          exact String.toList_inj.mp (List.append_cancel_left hlist)
        exact h.1 hnm
  · simp [qualifyTy, isMonoValTy]
  · cases h

/-- Family classification for demand-gating `ContainerPrim` intrinsic lowering. -/
inductive ContainerPrimFamily where
  | idxTable
  | idx16Table
  | addrMap
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Verified pure immutable container operations backed by `ContainerPrimSpec.containerPrimModule`. -/
inductive ContainerPrimOp where
  -- Memoized IdxTable (`Lists::List<V>`, 5 ops)
  | idxNil
  | idxCons
  | idxDrop
  | idxLookup
  | idxLookupOrDefault
  -- 16-way static radix Idx16Table (`&ContainerPrim::Idx16Node<V>`, 3 ops)
  | idx16Empty
  | idx16Set
  | idx16Get
  -- 16-way FlatRadixMap (`&ContainerPrim::RadixNode<V>`, 4 ops)
  | addrEmpty
  | addrInsert
  | addrFind
  | addrFindOrDefault
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Parse `@[circuit_intrinsic "ixvm.{table,map}.*"]` into a `ContainerPrimOp`. -/
def ContainerPrimOp.ofIntrinsicName? : String → Option ContainerPrimOp
  | "ixvm.table.idx_nil" => some .idxNil
  | "ixvm.table.idx_cons" => some .idxCons
  | "ixvm.table.idx_drop" => some .idxDrop
  | "ixvm.table.idx_lookup" => some .idxLookup
  | "ixvm.table.idx_lookup_or_default" => some .idxLookupOrDefault
  | "ixvm.table.idx16_empty" => some .idx16Empty
  | "ixvm.table.idx16_set" => some .idx16Set
  | "ixvm.table.idx16_get" => some .idx16Get
  | "ixvm.map.addr_empty" => some .addrEmpty
  | "ixvm.map.addr_insert" => some .addrInsert
  | "ixvm.map.addr_find" => some .addrFind
  | "ixvm.map.addr_find_or_default" => some .addrFindOrDefault
  | _ => none

/-- Canonical `@[circuit_intrinsic "..."]` name of a `ContainerPrimOp`. -/
def ContainerPrimOp.intrinsicName : ContainerPrimOp → String
  | .idxNil => "ixvm.table.idx_nil"
  | .idxCons => "ixvm.table.idx_cons"
  | .idxDrop => "ixvm.table.idx_drop"
  | .idxLookup => "ixvm.table.idx_lookup"
  | .idxLookupOrDefault => "ixvm.table.idx_lookup_or_default"
  | .idx16Empty => "ixvm.table.idx16_empty"
  | .idx16Set => "ixvm.table.idx16_set"
  | .idx16Get => "ixvm.table.idx16_get"
  | .addrEmpty => "ixvm.map.addr_empty"
  | .addrInsert => "ixvm.map.addr_insert"
  | .addrFind => "ixvm.map.addr_find"
  | .addrFindOrDefault => "ixvm.map.addr_find_or_default"

/-- Target qualified generic function name in `ContainerPrimSpec.containerPrimModule`. -/
def ContainerPrimOp.qualifiedCall : ContainerPrimOp → String
  | .idxNil => "ContainerPrim::idx_nil"
  | .idxCons => "ContainerPrim::idx_cons"
  | .idxDrop => "ContainerPrim::idx_drop"
  | .idxLookup => "ContainerPrim::idx_lookup"
  | .idxLookupOrDefault => "ContainerPrim::idx_lookup_or_default"
  | .idx16Empty => "ContainerPrim::idx16_empty"
  | .idx16Set => "ContainerPrim::idx16_set"
  | .idx16Get => "ContainerPrim::idx16_get"
  | .addrEmpty => "ContainerPrim::addr_empty"
  | .addrInsert => "ContainerPrim::addr_insert"
  | .addrFind => "ContainerPrim::addr_find"
  | .addrFindOrDefault => "ContainerPrim::addr_find_or_default"

/-- Monomorphized Formal Aiur call symbol of `op` instantiated at `Lower.qualifyTy valTy`. -/
def ContainerPrimOp.instanceSymbol (op : ContainerPrimOp) (valTy : Lower.Ty) : String :=
  genericFnSym op.qualifiedCall (qualifyTy valTy)

/-- Container family of `op`. -/
def ContainerPrimOp.family : ContainerPrimOp → ContainerPrimFamily
  | .idxNil | .idxCons | .idxDrop | .idxLookup | .idxLookupOrDefault => .idxTable
  | .idx16Empty | .idx16Set | .idx16Get => .idx16Table
  | .addrEmpty | .addrInsert | .addrFind | .addrFindOrDefault => .addrMap

/-- Operand arity of `op`. -/
def ContainerPrimOp.arity : ContainerPrimOp → Nat
  | .idxNil | .idx16Empty | .addrEmpty => 0
  | .idxCons | .idxDrop | .idxLookup | .idx16Get | .addrFind => 2
  | .idxLookupOrDefault | .idx16Set | .addrInsert | .addrFindOrDefault => 3

/-- Canonical `Lists::List<valTy>` type. -/
def idxListTy (valTy : Lower.Ty) : Lower.Ty := .named "Lists::List" [valTy]

/-- Canonical `Options::Option<valTy>` type. -/
def optValTy (valTy : Lower.Ty) : Lower.Ty := .named "Options::Option" [valTy]

/-- Canonical `&ContainerPrim::Idx16Node<valTy>` pointer type. -/
def idx16PtrValTy (valTy : Lower.Ty) : Lower.Ty :=
  .ptr (.named "ContainerPrim::Idx16Node" [valTy])

/-- Canonical `&ContainerPrim::RadixNode<valTy>` pointer type. -/
def radixPtrValTy (valTy : Lower.Ty) : Lower.Ty :=
  .ptr (.named "ContainerPrim::RadixNode" [valTy])

/-- Canonical Formal Aiur parameter types of `op.qualifiedCall<valTy>`. -/
def ContainerPrimOp.canonicalParamTys (op : ContainerPrimOp) (valTy : Lower.Ty) : List Lower.Ty :=
  match op with
  | .idxNil => []
  | .idxCons => [valTy, idxListTy valTy]
  | .idxDrop => [idxListTy valTy, .field]
  | .idxLookup => [idxListTy valTy, .field]
  | .idxLookupOrDefault => [idxListTy valTy, .field, valTy]
  | .idx16Empty => []
  | .idx16Set => [idx16PtrValTy valTy, .field, valTy]
  | .idx16Get => [idx16PtrValTy valTy, .field]
  | .addrEmpty => []
  | .addrInsert => [radixPtrValTy valTy, addrRefTy, valTy]
  | .addrFind => [radixPtrValTy valTy, addrRefTy]
  | .addrFindOrDefault => [radixPtrValTy valTy, addrRefTy, valTy]

/-- Canonical Formal Aiur return type of `op.qualifiedCall<valTy>`. -/
def ContainerPrimOp.canonicalResultTy (op : ContainerPrimOp) (valTy : Lower.Ty) : Lower.Ty :=
  match op with
  | .idxNil | .idxCons | .idxDrop => idxListTy valTy
  | .idxLookup | .idx16Get | .addrFind => optValTy valTy
  | .idxLookupOrDefault | .addrFindOrDefault => valTy
  | .idx16Empty | .idx16Set => idx16PtrValTy valTy
  | .addrEmpty | .addrInsert => radixPtrValTy valTy

theorem ContainerPrimOp.ofIntrinsicName_intrinsicName (op : ContainerPrimOp) :
    ContainerPrimOp.ofIntrinsicName? op.intrinsicName = some op := by
  cases op <;> rfl

theorem ContainerPrimOp.canonicalParamTys_length (op : ContainerPrimOp) (valTy : Lower.Ty) :
    (op.canonicalParamTys valTy).length = op.arity := by
  cases op <;> rfl

theorem ContainerPrimOp.hasDoubleColon_qualifiedCall (op : ContainerPrimOp) :
    hasDoubleColon op.qualifiedCall.toList = true := by
  cases op <;> decide

theorem qualifyName_containerPrimOp (op : ContainerPrimOp) :
    qualifyName op.qualifiedCall = op.qualifiedCall := by
  simp [qualifyName, op.hasDoubleColon_qualifiedCall]

/-! ## Section 2: Monomorphic `TypedRep` Adapter Descriptors, Generators & Proved Soundness -/

/-- Descriptor of a 2-constructor monomorphic `Option`-like enum `Prog::D<id>` carrying a
monomorphic value type `valTy` (`isMonoValTy valTy = true`), either unboxed (`boxed = false`,
`D<id>`) or pointer-boxed (`boxed = true`, `&D<id>`). -/
structure OptionEnumDesc where
  enumName : String
  noneCtor : String
  someCtor : String
  valTy : Lower.Ty
  boxed : Bool := false
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Inspect `enums` for an unboxed (`D<id>`) or pointer-boxed (`&D<id>`) monomorphic
`Option`-like `Prog::D<id>` enum matching `ty`. -/
def findOptionEnumDesc (enums : List Aiur.Generic.EnumDecl) (ty : Lower.Ty) :
    Option OptionEnumDesc :=
  let (nm?, boxed) : Option String × Bool :=
    match ty with
    | .named nm [] => (some nm, false)
    | .ptr (.named nm []) => (some nm, true)
    | _ => (none, false)
  match nm? with
  | some nm =>
    if nm == "Obj" || nm == "Prog::Obj" then none
    else match enums.find? (·.name == nm) with
      | some ed =>
        if ed.typeParams.isEmpty && ed.constructors.length == 2 then
          match ed.constructors.find? (·.fields.isEmpty),
                ed.constructors.find? (fun c => c.fields.length == 1) with
          | some cNone, some cSome =>
            match cSome.fields with
            | [vt] =>
              if isMonoValTy vt then
                some { enumName := nm, noneCtor := cNone.name, someCtor := cSome.name,
                       valTy := vt, boxed }
              else none
            | _ => none
          | _, _ => none
        else none
      | none => none
  | none => none

/-- Descriptor of a 2-constructor 0-field monomorphic `Bool` enum `Prog::E<id>`. -/
structure BoolEnumDesc where
  enumName : String
  falseCtor : String
  trueCtor : String
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Inspect `enums` for a 2-constructor 0-field `Bool` enum matching `ty`. -/
def findBoolEnumDesc (enums : List Aiur.Generic.EnumDecl) (ty : Lower.Ty) :
    Option BoolEnumDesc :=
  match ty with
  | .named nm [] =>
    if nm == "Obj" || nm == "Prog::Obj" then none
    else match enums.find? (·.name == nm) with
      | some ed =>
        if ed.typeParams.isEmpty then
          match ed.constructors with
          | [c0, c1] =>
            if c0.fields.isEmpty && c1.fields.isEmpty then
              some { enumName := nm, falseCtor := c0.name, trueCtor := c1.name }
            else none
          | _ => none
        else none
      | none => none
  | _ => none

/-- Descriptor of a monomorphic `Prog::D<id>` value-list enum (2 constructors: nullary `nilCtor`
and binary `consCtor` carrying a monomorphic 1-column `elemTy` plus recursive `&D<id>` tail),
either unboxed (`boxed = false`, `.named nm []`) or pointer-boxed (`boxed = true`,
`.ptr (.named nm [])`, as emitted by `TypedRep.dataIsPtr` for cyclic lists). -/
structure DataValListDesc where
  enumName : String
  nilCtor : String
  consCtor : String
  elemTy : Lower.Ty
  boxed : Bool := false
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Formal Aiur type of the list described by `d` (unboxed `D<id>` or boxed `&D<id>`). -/
def DataValListDesc.aiurTy (d : DataValListDesc) : Lower.Ty :=
  if d.boxed then .ptr (.named d.enumName []) else .named d.enumName []

/-- Inspect `enums` for a monomorphic `Prog::D<id>` value-list enum matching `ty`
(either unboxed `.named nm []` or boxed `.ptr (.named nm [])`). -/
def findDataValListDesc (enums : List Aiur.Generic.EnumDecl) (ty : Lower.Ty) :
    Option DataValListDesc :=
  let (nm?, boxed) := match ty with
    | .named nm [] => (some nm, false)
    | .ptr (.named nm []) => (some nm, true)
    | _ => (none, false)
  match nm? with
  | none => none
  | some nm =>
    if nm == "Obj" || nm == "Prog::Obj" then none
    else match enums.find? (·.name == nm) with
      | some ed =>
        if ed.typeParams.isEmpty && ed.constructors.length == 2 then
          match ed.constructors.find? (·.fields.isEmpty) with
          | some cNil =>
            match ed.constructors.find? (fun c =>
                match c.fields with
                | [vt, .ptr (.named nm' [])] => nm' == nm && isMonoValTy vt
                | _ => false) with
            | some cCons =>
              match cCons.fields with
              | [vt, _] =>
                some { enumName := nm, nilCtor := cNil.name, consCtor := cCons.name,
                       elemTy := vt, boxed := boxed }
              | _ => none
            | none => none
          | none => none
        else none
      | none => none

/-- Helper name for converting a `Prog::D<id>` value list to `Lists::List<d.elemTy>`. -/
def dataValListToListName (d : DataValListDesc) : String :=
  (if d.boxed then "_cp_pdlist_to_list_" else "_cp_dlist_to_list_") ++ d.enumName

/-- Helper name for converting `Lists::List<d.elemTy>` back to a `Prog::D<id>` value list. -/
def listToDataValListName (d : DataValListDesc) : String :=
  (if d.boxed then "_cp_list_to_pdlist_" else "_cp_list_to_dlist_") ++ d.enumName

/-- Body of the recursive `Prog::D<id> | &Prog::D<id> → Lists::List<d.elemTy>` adapter chip. -/
def dataValListToListBody (d : DataValListDesc) : Expr :=
  let scrut := if d.boxed then .load (vE "xs") else vE "xs"
  let tlArg := if d.boxed then vE "tl" else .load (vE "tl")
  matchE scrut
    [ (.construct (.named d.enumName []) d.nilCtor [],
       .call "ContainerPrim::idx_nil" (some [d.elemTy]) [])
    , (.construct (.named d.enumName []) d.consCtor [.bind "hd", .bind "tl"],
       .call "ContainerPrim::idx_cons" (some [d.elemTy])
         [vE "hd", callE (dataValListToListName d) [tlArg]]) ]

/-- Body of the recursive `Lists::List<d.elemTy> → Prog::D<id> | &Prog::D<id>` adapter chip. -/
def listToDataValListBody (d : DataValListDesc) : Expr :=
  let nilBody := .construct d.enumName (some []) d.nilCtor []
  let recCall := callE (listToDataValListName d) [vE "tl"]
  let consBody := .construct d.enumName (some []) d.consCtor
    [vE "hd", if d.boxed then recCall else .store recCall]
  matchE (.load (vE "xs"))
    [ (.construct (.named "Lists::Node" [d.elemTy]) "Nil" [],
       if d.boxed then .store nilBody else nilBody)
    , (.construct (.named "Lists::Node" [d.elemTy]) "Cons" [.bind "hd", .bind "tl"],
       if d.boxed then .store consBody else consBody) ]

/-- Generated `Lower.Fn` converting `Prog::D<id>` (unboxed or boxed) value lists to
`Lists::List<d.elemTy>`. -/
def dataValListToListFn (d : DataValListDesc) : Fn :=
  { name := dataValListToListName d
    typeParams := []
    params := [("xs", d.aiurTy)]
    result := idxListTy d.elemTy
    body := dataValListToListBody d
    isInline := false }

/-- Generated `Lower.Fn` converting `Lists::List<d.elemTy>` back to `Prog::D<id>`
(unboxed or boxed) value lists. -/
def listToDataValListFn (d : DataValListDesc) : Fn :=
  { name := listToDataValListName d
    typeParams := []
    params := [("xs", idxListTy d.elemTy)]
    result := d.aiurTy
    body := listToDataValListBody d
    isInline := false }

theorem isPlainExpr_dataValListToListBody (d : DataValListDesc) :
    isPlainExpr (dataValListToListBody d) = true := by
  unfold dataValListToListBody; cases d.boxed <;> rfl

theorem isPlainExpr_listToDataValListBody (d : DataValListDesc) :
    isPlainExpr (listToDataValListBody d) = true := by
  unfold listToDataValListBody; cases d.boxed <;> rfl


/-! ## Section 3: Lowering Pass, Resolver, Validator & Plainness Preservation -/

private def unwrapIdxListParam (enums : List Aiur.Generic.EnumDecl) (valTy : Lower.Ty)
    (p : String × Lower.Ty) : Option Expr :=
  if p.2 == idxListTy valTy then some (vE p.1)
  else
    match findDataValListDesc enums p.2 with
    | some d => if d.elemTy == valTy then some (callE (dataValListToListName d) [vE p.1]) else none
    | none => none

private def wrapIdxListResult (enums : List Aiur.Generic.EnumDecl) (valTy resultTy : Lower.Ty)
    (raw : Expr) : Option Expr :=
  if resultTy == idxListTy valTy then some raw
  else
    match findDataValListDesc enums resultTy with
    | some d => if d.elemTy == valTy then some (callE (listToDataValListName d) [raw]) else none
    | none => none

private def wrapOptionResult (enums : List Aiur.Generic.EnumDecl) (valTy resultTy : Lower.Ty)
    (raw : Expr) : Option Expr :=
  if resultTy == optValTy valTy then some raw
  else
    match findOptionEnumDesc enums resultTy with
    | some od =>
      if od.valTy == valTy then
        let noneE : Expr := .construct od.enumName (some []) od.noneCtor []
        let someE : Expr := .construct od.enumName (some []) od.someCtor [vE "_cp_ov"]
        let wrap (e : Expr) : Expr := if od.boxed then .store e else e
        some (matchE raw
          [ (.construct (.named "Options::Option" [valTy]) "None" [], wrap noneE)
          , (.construct (.named "Options::Option" [valTy]) "Some" [.bind "_cp_ov"], wrap someE) ])
      else none
    | none => none

private def wrapIdx16GetResult (enums : List Aiur.Generic.EnumDecl) (valTy resultTy : Lower.Ty)
    (raw : Expr) : Option Expr :=
  match wrapOptionResult enums valTy resultTy raw with
  | some e => some e
  | none =>
    if valTy == .field then
      if resultTy == .field then
        some (matchE raw
          [ (.construct (.named "Options::Option" [.field]) "None" [], litE 0)
          , (.construct (.named "Options::Option" [.field]) "Some" [.bind "_cp_ov"], vE "_cp_ov") ])
      else
        match findBoolEnumDesc enums resultTy with
        | some bd =>
          some (matchE raw
            [ (.construct (.named "Options::Option" [.field]) "None" [],
               .construct bd.enumName (some []) bd.falseCtor [])
            , (.construct (.named "Options::Option" [.field]) "Some" [.wildcard],
               .construct bd.enumName (some []) bd.trueCtor []) ])
        | none => none
    else none

private def unwrapAddrKeyParam (enums : List Aiur.Generic.EnumDecl)
    (p : String × Lower.Ty) : Option (Expr × (Expr → Expr)) :=
  if p.2 == addrRefTy then some (vE p.1, id)
  else
    match findDigestWordsSpec enums p.2 with
    | some (dKey, isObjs) =>
      let varNames := (List.range 8).map fun i => "_cp_dw_" ++ p.1 ++ "_" ++ String.ofList (Lower.natDigits i)
      let pats : List Pat := (List.range 8).map fun i =>
        let v := varNames[i]?.getD "_cp_dw"
        if isObjs[i]?.getD false then Lower.pN (.bind v) else .bind v
      let pat : Pat := .construct (.named dKey.enumName []) dKey.mkCtor pats
      some (callE "ContainerPrim::addr_of_words8" (varNames.map vE),
        fun body => .letValue pat (vE p.1) body)
    | none => none

private def idxListParamAdapters (enums : List Aiur.Generic.EnumDecl) (valTy ty : Lower.Ty) : List Fn :=
  match findDataValListDesc enums ty with
  | some d => if d.elemTy == valTy then [dataValListToListFn d] else []
  | none => []

private def idxListResultAdapters (enums : List Aiur.Generic.EnumDecl) (valTy ty : Lower.Ty) : List Fn :=
  match findDataValListDesc enums ty with
  | some d => if d.elemTy == valTy then [listToDataValListFn d] else []
  | none => []

/-- Binding of a lowered `Prog` function `fnName` to a monomorphic instantiation
`op<valTy>` of a verified `ContainerPrimOp`. -/
structure ContainerPrimBinding where
  fnName : String
  op : ContainerPrimOp
  valTy : Lower.Ty
  canInline : Bool := true
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Configuration for `lowerContainerPrimOps` and `lowerContainerPrimProgram`. -/
structure ContainerPrimConfig where
  bindings : List ContainerPrimBinding := []
  enums : List Aiur.Generic.EnumDecl := []
  enableIdxTable : Bool := true
  enableIdx16Table : Bool := true
  enableAddrMap : Bool := true
  inlineOps : Bool := true
  pruneRoots : Option (List String) := none
  deriving BEq, Repr, Inhabited

/-- Whether `op` is enabled under `cfg`. -/
def containerPrimOpEnabled (cfg : ContainerPrimConfig) (op : ContainerPrimOp) : Bool :=
  match op.family with
  | .idxTable => cfg.enableIdxTable
  | .idx16Table => cfg.enableIdx16Table
  | .addrMap => cfg.enableAddrMap

/-- Direct inline Formal Aiur expression for a canonical-ABI monomorphic `ContainerPrimOp`. -/
def containerPrimOpExpr (op : ContainerPrimOp) (valTy : Lower.Ty) (xs : List Expr) : Option Expr :=
  if isMonoValTy valTy && xs.length == op.arity then
    some (.call op.qualifiedCall (some [valTy]) xs)
  else none

/-- Enum-adapted `TypedRep` body synthesis (used when `enums ≠ []` and `isMonoValTy valTy`). -/
def containerPrimAdaptedBody (enums : List Aiur.Generic.EnumDecl) (op : ContainerPrimOp)
    (valTy : Lower.Ty) (params : List (String × Lower.Ty)) (resultTy : Lower.Ty) : Option Expr :=
  if !isMonoValTy valTy then none
  else
    match op, params with
    | .idxNil, [] =>
      wrapIdxListResult enums valTy resultTy (.call op.qualifiedCall (some [valTy]) [])
    | .idxCons, [(hd, hdTy), ptl] =>
      if hdTy == valTy then
        match unwrapIdxListParam enums valTy ptl with
        | some tlE =>
          wrapIdxListResult enums valTy resultTy
            (.call op.qualifiedCall (some [valTy]) [vE hd, tlE])
        | none => none
      else none
    | .idxDrop, [pl, (idx, idxTy)] =>
      if idxTy == .field then
        match unwrapIdxListParam enums valTy pl with
        | some lE =>
          wrapIdxListResult enums valTy resultTy
            (.call op.qualifiedCall (some [valTy]) [lE, vE idx])
        | none => none
      else none
    | .idxLookup, [p0, p1] =>
      if p1.2 == .field then
        match unwrapIdxListParam enums valTy p0 with
        | some lE =>
          wrapOptionResult enums valTy resultTy
            (.call op.qualifiedCall (some [valTy]) [lE, vE p1.1])
        | none => none
      else if p0.2 == .field then
        match unwrapIdxListParam enums valTy p1 with
        | some lE =>
          wrapOptionResult enums valTy resultTy
            (.call op.qualifiedCall (some [valTy]) [lE, vE p0.1])
        | none => none
      else none
    | .idxLookupOrDefault, [pl, (idx, idxTy), (dv, dvTy)] =>
      if idxTy == .field && dvTy == valTy && resultTy == valTy then
        match unwrapIdxListParam enums valTy pl with
        | some lE => some (.call op.qualifiedCall (some [valTy]) [lE, vE idx, vE dv])
        | none => none
      else none
    | .idx16Empty, [] =>
      if resultTy == idx16PtrValTy valTy then
        some (.call op.qualifiedCall (some [valTy]) [])
      else none
    | .idx16Set, [(pn, pnTy), (idx, idxTy), (val, vTy)] =>
      if pnTy == idx16PtrValTy valTy && idxTy == .field && vTy == valTy &&
          resultTy == idx16PtrValTy valTy then
        some (.call op.qualifiedCall (some [valTy]) [vE pn, vE idx, vE val])
      else none
    | .idx16Set, [(pn, pnTy), (idx, idxTy)] =>
      if valTy == .field && pnTy == idx16PtrValTy valTy && idxTy == .field &&
          resultTy == idx16PtrValTy valTy then
        some (.call op.qualifiedCall (some [valTy]) [vE pn, vE idx, litE 1])
      else none
    | .idx16Get, [(pn, pnTy), (idx, idxTy)] =>
      if pnTy == idx16PtrValTy valTy && idxTy == .field then
        wrapIdx16GetResult enums valTy resultTy
          (.call op.qualifiedCall (some [valTy]) [vE pn, vE idx])
      else none
    | .addrEmpty, [] =>
      if resultTy == radixPtrValTy valTy then
        some (.call op.qualifiedCall (some [valTy]) [])
      else none
    | .addrInsert, [(pn, pnTy), pk, (val, vTy)] =>
      if pnTy == radixPtrValTy valTy && vTy == valTy && resultTy == radixPtrValTy valTy then
        match unwrapAddrKeyParam enums pk with
        | some (kE, wK) =>
          some (wK (.call op.qualifiedCall (some [valTy]) [vE pn, kE, vE val]))
        | none => none
      else none
    | .addrFind, [(pn, pnTy), pk] =>
      if pnTy == radixPtrValTy valTy then
        match unwrapAddrKeyParam enums pk with
        | some (kE, wK) =>
          (wrapOptionResult enums valTy resultTy
            (.call op.qualifiedCall (some [valTy]) [vE pn, kE])).map wK
        | none => none
      else none
    | .addrFindOrDefault, [(pn, pnTy), pk, (dv, dvTy)] =>
      if pnTy == radixPtrValTy valTy && dvTy == valTy && resultTy == valTy then
        match unwrapAddrKeyParam enums pk with
        | some (kE, wK) =>
          some (wK (.call op.qualifiedCall (some [valTy]) [vE pn, kE, vE dv]))
        | none => none
      else none
    | .addrFindOrDefault, [(pn, pnTy), pk] =>
      if valTy == .field && pnTy == radixPtrValTy valTy && resultTy == .field then
        match unwrapAddrKeyParam enums pk with
        | some (kE, wK) =>
          some (wK (.call op.qualifiedCall (some [valTy]) [vE pn, kE, litE 0]))
        | none => none
      else none
    | _, _ => none

/-- Unified function-body lowering for a monomorphic `ContainerPrimOp<valTy>`:
1. Enforces `isMonoValTy valTy = true` fail-closed (never `Prog::Obj`),
2. Direct canonical `ContainerPrim` ABI (`params.map Prod.snd == op.canonicalParamTys valTy` and
   `resultTy == op.canonicalResultTy valTy`),
3. Monomorphic enum-adapted `TypedRep` ABI when `!enums.isEmpty`. -/
def containerPrimOpBody (op : ContainerPrimOp) (valTy : Lower.Ty)
    (params : List (String × Lower.Ty)) (resultTy : Lower.Ty)
    (enums : List Aiur.Generic.EnumDecl := []) : Option Expr :=
  if !isMonoValTy valTy then none
  else if params.map Prod.snd == op.canonicalParamTys valTy &&
      resultTy == op.canonicalResultTy valTy then
    some (.call op.qualifiedCall (some [valTy]) (params.map fun p => vE p.1))
  else if !enums.isEmpty then
    containerPrimAdaptedBody enums op valTy params resultTy
  else none

/-- Infer a concrete monomorphic value type `valTy` (`isMonoValTy valTy = true`) for `op`
from a lowered function's parameter types, return type, and enum declarations. -/
def inferContainerValTy? (enums : List Aiur.Generic.EnumDecl) (op : ContainerPrimOp)
    (paramTys : List Lower.Ty) (resultTy : Lower.Ty) : Option Lower.Ty :=
  let fromOptionResult : Option Lower.Ty :=
    match resultTy with
    | .named "Options::Option" [vt] => some vt
    | _ => (findOptionEnumDesc enums resultTy).map (·.valTy)
  let cand? : Option Lower.Ty :=
    match op with
    | .idxNil =>
      match resultTy with
      | .named "Lists::List" [vt] => some vt
      | _ => (findDataValListDesc enums resultTy).map (·.elemTy)
    | .idxCons => paramTys[0]?
    | .idxDrop =>
      match paramTys[0]? with
      | some (Aiur.Generic.Ty.named "Lists::List" [vt]) => some vt
      | some ty => (findDataValListDesc enums ty).map (·.elemTy)
      | none => none
    | .idxLookup =>
      let listTy? :=
        match paramTys[0]? with
        | some Aiur.Generic.Ty.field => paramTys[1]?
        | other => other
      match listTy? with
      | some (Aiur.Generic.Ty.named "Lists::List" [vt]) => some vt
      | some ty => (findDataValListDesc enums ty).map (·.elemTy)
      | none => none
    | .idxLookupOrDefault => paramTys[2]?
    | .idx16Empty =>
      match resultTy with
      | .ptr (.named "ContainerPrim::Idx16Node" [vt]) => some vt
      | _ => none
    | .idx16Set =>
      match paramTys[2]? with
      | some vt => some vt
      | none =>
        if paramTys.length == 2 && paramTys[1]? == some Aiur.Generic.Ty.field then
          some Aiur.Generic.Ty.field
        else none
    | .idx16Get =>
      match paramTys[0]? with
      | some (Aiur.Generic.Ty.ptr (Aiur.Generic.Ty.named "ContainerPrim::Idx16Node" [vt])) => some vt
      | _ =>
        match fromOptionResult with
        | some vt => some vt
        | none =>
          if resultTy == .field || (findBoolEnumDesc enums resultTy).isSome then
            some Aiur.Generic.Ty.field
          else none
    | .addrEmpty =>
      match resultTy with
      | .ptr (.named "ContainerPrim::RadixNode" [vt]) => some vt
      | _ => none
    | .addrInsert => paramTys[2]?
    | .addrFind =>
      match paramTys[0]? with
      | some (Aiur.Generic.Ty.ptr (Aiur.Generic.Ty.named "ContainerPrim::RadixNode" [vt])) => some vt
      | _ => fromOptionResult
    | .addrFindOrDefault =>
      match paramTys[2]? with
      | some vt => some vt
      | none =>
        if paramTys.length == 2 && resultTy == .field then some Aiur.Generic.Ty.field else none
  match cand? with
  | some vt => if isMonoValTy vt then some vt else none
  | none => none

/-- Local call-site rewriter for bound `ContainerPrimOp`s:
only inlines canonical-ABI bindings with `canInline = true` directly at call sites;
enum-adapted wrappers keep their body rewritten as shared chips. -/
def lowerContainerPrimCall (bindings : List ContainerPrimBinding) (inlineOps : Bool)
    (nm : String) (targs : Option (List Lower.Ty)) (xs' : List Expr) : Expr :=
  if inlineOps && targs == some [] then
    match bindings.find? (·.fnName == nm) with
    | some b =>
      if !b.canInline then .call nm targs xs'
      else (containerPrimOpExpr b.op b.valTy xs').getD (.call nm targs xs')
    | none => .call nm targs xs'
  else .call nm targs xs'

mutual

/-- Strictly structural bottom-up `ContainerPrim` intrinsic expression rewriter. -/
def lowerContainerPrimExpr (bindings : List ContainerPrimBinding) (inlineOps : Bool) : Expr → Expr
  | .call nm targs xs =>
    lowerContainerPrimCall bindings inlineOps nm targs (lowerContainerPrimExprList bindings inlineOps xs)
  | .tuple xs => .tuple (lowerContainerPrimExprList bindings inlineOps xs)
  | .array xs => .array (lowerContainerPrimExprList bindings inlineOps xs)
  | .construct ty targs nm xs =>
    .construct ty targs nm (lowerContainerPrimExprList bindings inlineOps xs)
  | .constructAs ty targs nm xs =>
    .constructAs ty targs nm (lowerContainerPrimExprList bindings inlineOps xs)
  | .record ty fs => .record ty (lowerContainerPrimExprList bindings inlineOps fs)
  | .update ty fs => .update ty (lowerContainerPrimExprList bindings inlineOps fs)
  | .builtin op xs => .builtin op (lowerContainerPrimExprList bindings inlineOps xs)
  | .repeat x n => .repeat (lowerContainerPrimExpr bindings inlineOps x) n
  | .index x i => .index (lowerContainerPrimExpr bindings inlineOps x) i
  | .slice x a b => .slice (lowerContainerPrimExpr bindings inlineOps x) a b
  | .member x f => .member (lowerContainerPrimExpr bindings inlineOps x) f
  | .project x i => .project (lowerContainerPrimExpr bindings inlineOps x) i
  | .store x => .store (lowerContainerPrimExpr bindings inlineOps x)
  | .load x => .load (lowerContainerPrimExpr bindings inlineOps x)
  | .hint ty x ch => .hint ty (lowerContainerPrimExpr bindings inlineOps x) ch
  | .neg x => .neg (lowerContainerPrimExpr bindings inlineOps x)
  | .binary op x y =>
    .binary op (lowerContainerPrimExpr bindings inlineOps x)
      (lowerContainerPrimExpr bindings inlineOps y)
  | .letValue p x b =>
    .letValue p (lowerContainerPrimExpr bindings inlineOps x)
      (lowerContainerPrimExpr bindings inlineOps b)
  | .matchValue s arms =>
    .matchValue (lowerContainerPrimExpr bindings inlineOps s)
      (lowerContainerPrimArms bindings inlineOps arms)
  | .literal n => .literal n
  | .var x => .var x
  | .global nm targs => .global nm targs
  | .control c e => .control c e

def lowerContainerPrimExprList (bindings : List ContainerPrimBinding) (inlineOps : Bool) :
    List Expr → List Expr
  | [] => []
  | x :: xs =>
    lowerContainerPrimExpr bindings inlineOps x :: lowerContainerPrimExprList bindings inlineOps xs

def lowerContainerPrimArms (bindings : List ContainerPrimBinding) (inlineOps : Bool) :
    List (Pat × Expr) → List (Pat × Expr)
  | [] => []
  | (p, b) :: rest =>
    (p, lowerContainerPrimExpr bindings inlineOps b) :: lowerContainerPrimArms bindings inlineOps rest

end

/-- Lower a single `Lower.Fn` under `bindings`. -/
def lowerContainerPrimFn (bindings : List ContainerPrimBinding) (inlineOps : Bool) (f : Fn)
    (enums : List Aiur.Generic.EnumDecl := []) : Fn :=
  match bindings.find? (·.fnName == f.name) with
  | some b =>
    if f.typeParams.isEmpty then
      match containerPrimOpBody b.op b.valTy f.params f.result enums with
      | some body' => { f with body := body', isInline := b.canInline }
      | none => { f with body := lowerContainerPrimExpr bindings inlineOps f.body }
    else
      { f with body := lowerContainerPrimExpr bindings inlineOps f.body }
  | none =>
    { f with body := lowerContainerPrimExpr bindings inlineOps f.body }

/-- Adapter helper functions demanded by a single bound `ContainerPrim` function against `enums`. -/
def adaptersForContainerPrimFn (enums : List Aiur.Generic.EnumDecl) (b : ContainerPrimBinding)
    (f : Fn) : List Fn :=
  if enums.isEmpty || !f.typeParams.isEmpty || !isMonoValTy b.valTy then []
  else if f.params.map Prod.snd == b.op.canonicalParamTys b.valTy &&
      f.result == b.op.canonicalResultTy b.valTy then []
  else
    match b.op, f.params with
    | .idxNil, [] => idxListResultAdapters enums b.valTy f.result
    | .idxCons, [_, (_, tlTy)] =>
      idxListParamAdapters enums b.valTy tlTy ++ idxListResultAdapters enums b.valTy f.result
    | .idxDrop, [(_, lTy), _] =>
      idxListParamAdapters enums b.valTy lTy ++ idxListResultAdapters enums b.valTy f.result
    | .idxLookup, [(_, lTy), (_, rTy)] =>
      if lTy == .field then idxListParamAdapters enums b.valTy rTy
      else idxListParamAdapters enums b.valTy lTy
    | .idxLookupOrDefault, [(_, lTy), _, _] =>
      idxListParamAdapters enums b.valTy lTy
    | _, _ => []

private def dedupFnsByName (seen : List String) : List Fn → List Fn
  | [] => []
  | f :: rest =>
    if seen.contains f.name then dedupFnsByName seen rest
    else f :: dedupFnsByName (f.name :: seen) rest

/-- Deduplicated `Prog` adapter helper functions demanded by `active` bindings over `fns`. -/
def demandedContainerPrimAdapters (enums : List Aiur.Generic.EnumDecl)
    (active : List ContainerPrimBinding) (fns : List Fn) : List Fn :=
  let raw := fns.flatMap fun f =>
    match active.find? (·.fnName == f.name) with
    | some b => adaptersForContainerPrimFn enums b f
    | none => []
  dedupFnsByName (fns.map (·.name)) raw

/-- Active bindings enabled by `cfg : ContainerPrimConfig`. -/
def activeContainerPrimBindings (cfg : ContainerPrimConfig) : List ContainerPrimBinding :=
  cfg.bindings.filter (fun b => containerPrimOpEnabled cfg b.op)

/-- Core `ContainerPrim` intrinsic lowering pass on a list of `Lower.Fn`s (before pruning). -/
def lowerContainerPrimOpsCore (cfg : ContainerPrimConfig) (fns : List Fn) : List Fn :=
  let active := activeContainerPrimBindings cfg
  if active.isEmpty then fns
  else
    let adapters := demandedContainerPrimAdapters cfg.enums active fns
    fns.map (fun f => lowerContainerPrimFn active cfg.inlineOps f cfg.enums) ++ adapters

/-- Full `ContainerPrim` intrinsic lowering pass (with optional `pruneUnreachable`). -/
def lowerContainerPrimOps (cfg : ContainerPrimConfig) (fns : List Fn) : List Fn :=
  let lowered := lowerContainerPrimOpsCore cfg fns
  match cfg.pruneRoots with
  | some roots => pruneUnreachable roots lowered
  | none => lowered

/-! ### Opaque Container Type-Elimination Pass (`&Prog::D<id> → &ContainerPrim::{RadixNode,Idx16Node}<V>`) -/

/-- Target `ContainerPrim` node representation for opaque boxed `Prog::D<id>` container elimination. -/
inductive OpaqueContainerKind where
  | radixMap
  | idx16Table
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Specification replacing an opaque boxed `Prog::D<id>` container enum (with unique nullary
`emptyCtor`) by a verified monomorphic `&ContainerPrim::{RadixNode,Idx16Node}<valTy>` handle. -/
structure OpaqueContainerSpec where
  enumName : String
  emptyCtor : String
  kind : OpaqueContainerKind
  valTy : Lower.Ty
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Target Formal Aiur pointer type (`&ContainerPrim::RadixNode<V>` or `&ContainerPrim::Idx16Node<V>`). -/
def OpaqueContainerSpec.targetPtrTy (s : OpaqueContainerSpec) : Lower.Ty :=
  match s.kind with
  | .radixMap => radixPtrValTy s.valTy
  | .idx16Table => idx16PtrValTy s.valTy

/-- Qualified instantiated core enum symbol for `s`'s target `ContainerPrim` node. -/
def OpaqueContainerSpec.targetCoreEnum (s : OpaqueContainerSpec) : String :=
  match s.kind with
  | .radixMap => radixNodeEnum (qualifyTy s.valTy)
  | .idx16Table => idx16NodeEnum (qualifyTy s.valTy)

/-- Core `Aiur.Ty` of `s`'s target `ContainerPrim` node. -/
def OpaqueContainerSpec.targetCoreTy (s : OpaqueContainerSpec) : Aiur.Ty :=
  .enum s.targetCoreEnum

/-- Plain call expression constructing an empty container of kind `s`. -/
def OpaqueContainerSpec.emptyCallExpr (s : OpaqueContainerSpec) : Expr :=
  match s.kind with
  | .radixMap => .call "ContainerPrim::addr_empty" (some [s.valTy]) []
  | .idx16Table => .call "ContainerPrim::idx16_empty" (some [s.valTy]) []

/-- Qualified instantiated function symbol for `s.emptyCallExpr`. -/
def OpaqueContainerSpec.emptyCallSym (s : OpaqueContainerSpec) : String :=
  match s.kind with
  | .radixMap => genericFnSym "ContainerPrim::addr_empty" (qualifyTy s.valTy)
  | .idx16Table => genericFnSym "ContainerPrim::idx16_empty" (qualifyTy s.valTy)

mutual

/-- Rewrite `.ptr (.named s.enumName [])` → `s.targetPtrTy` throughout a `Lower.Ty`. -/
def rewriteOpaqueTy (specs : List OpaqueContainerSpec) : Lower.Ty → Lower.Ty
  | .ptr (.named nm []) =>
    match specs.find? (·.enumName == nm) with
    | some s => s.targetPtrTy
    | none => .ptr (.named nm [])
  | .ptr t => .ptr (rewriteOpaqueTy specs t)
  | .named nm args => .named nm (rewriteOpaqueTyList specs args)
  | .tuple ts => .tuple (rewriteOpaqueTyList specs ts)
  | .array t n => .array (rewriteOpaqueTy specs t) n
  | .field => .field
  | .param p => .param p

def rewriteOpaqueTyList (specs : List OpaqueContainerSpec) : List Lower.Ty → List Lower.Ty
  | [] => []
  | t :: ts => rewriteOpaqueTy specs t :: rewriteOpaqueTyList specs ts

end

mutual

/-- Core-type mirror of `rewriteOpaqueTy`: maps `.enum (qualified s.enumName)` → `s.targetCoreTy`. -/
def rewriteOpaqueCoreTy (specs : List OpaqueContainerSpec) : Aiur.Ty → Aiur.Ty
  | .field => .field
  | .enum en =>
    match specs.find? (fun s => qualified s.enumName == en) with
    | some s => s.targetCoreTy
    | none => .enum en
  | .tuple ts => .tuple (rewriteOpaqueCoreTyList specs ts)
  | .ptr t => .ptr (rewriteOpaqueCoreTy specs t)

def rewriteOpaqueCoreTyList (specs : List OpaqueContainerSpec) : List Aiur.Ty → List Aiur.Ty
  | [] => []
  | t :: ts => rewriteOpaqueCoreTy specs t :: rewriteOpaqueCoreTyList specs ts

end

mutual

/-- True iff `ty` contains an unboxed `.named enumName []` (not directly beneath `.ptr`). -/
def tyHasUnboxedOpaque (enumName : String) : Lower.Ty → Bool
  | .ptr (.named _ []) => false
  | .ptr t => tyHasUnboxedOpaque enumName t
  | .named nm args => (nm == enumName) || tyHasUnboxedOpaqueList enumName args
  | .tuple ts => tyHasUnboxedOpaqueList enumName ts
  | .array t _ => tyHasUnboxedOpaque enumName t
  | .field | .param _ => false

def tyHasUnboxedOpaqueList (enumName : String) : List Lower.Ty → Bool
  | [] => false
  | t :: ts => tyHasUnboxedOpaque enumName t || tyHasUnboxedOpaqueList enumName ts

end

mutual

/-- True iff `ty` mentions `enumName` anywhere (boxed or unboxed). -/
def tyMentionsOpaque (enumName : String) : Lower.Ty → Bool
  | .named nm args => (nm == enumName) || tyMentionsOpaqueList enumName args
  | .ptr t | .array t _ => tyMentionsOpaque enumName t
  | .tuple ts => tyMentionsOpaqueList enumName ts
  | .field | .param _ => false

def tyMentionsOpaqueList (enumName : String) : List Lower.Ty → Bool
  | [] => false
  | t :: ts => tyMentionsOpaque enumName t || tyMentionsOpaqueList enumName ts

end

/-- True iff nominal enum name `nm` refers to an eliminated opaque container or a `ContainerPrim`
radix node enum (forbidden in non-bound patterns, non-empty constructors, and hint types). -/
def isOpaqueEnumName (specs : List OpaqueContainerSpec) (nm : String) : Bool :=
  specs.any (fun s => nm == s.enumName || nm == qualified s.enumName) ||
  nm == "ContainerPrim::RadixNode" ||
  nm == "ContainerPrim::Idx16Node" ||
  nm.toList.head? == some '$'

mutual

/-- True iff `ty` is pointer-free and mentions no eliminated opaque container enum
(permits `.field`, `.tuple`, `.array`, and non-opaque `.named` enums/structs such as
`@[circuit_guess]` unboxed hint structs). -/
def tyOpaqueSafeForHint (specs : List OpaqueContainerSpec) : Lower.Ty → Bool
  | .field => true
  | .tuple ts => tyOpaqueSafeForHintList specs ts
  | .array t _ => tyOpaqueSafeForHint specs t
  | .named nm args => !isOpaqueEnumName specs nm && tyOpaqueSafeForHintList specs args
  | .ptr _ | .param _ => false

def tyOpaqueSafeForHintList (specs : List OpaqueContainerSpec) : List Lower.Ty → Bool
  | [] => true
  | t :: ts => tyOpaqueSafeForHint specs t && tyOpaqueSafeForHintList specs ts

end

mutual

/-- Fail-closed pattern safety predicate for opaque container type elimination. -/
def patOpaqueSafe (specs : List OpaqueContainerSpec) : Pat → Bool
  | .wildcard | .bind _ | .literal _ => true
  | .tuple ps | .array ps => patOpaqueSafeList specs ps
  | .construct ty _ ps =>
    (match ty with
     | .named nm _ => !isOpaqueEnumName specs nm
     | _ => false) && patOpaqueSafeList specs ps
  | .global _ _ | .load _ | .orElse _ _ _ | .repeat _ _ | .record _ _ | .constructAs _ _ _ _ => false

def patOpaqueSafeList (specs : List OpaqueContainerSpec) : List Pat → Bool
  | [] => true
  | p :: ps => patOpaqueSafe specs p && patOpaqueSafeList specs ps

end

/-- True iff pattern `p` can never match an unboxed opaque container enum value
(`s.targetCoreTy = .enum s.targetCoreEnum` or `.enum (qualified s.enumName)`),
i.e. `p` is a literal, tuple, array, or non-opaque constructor pattern (never `.wildcard` or `.bind`). -/
def patRejectsOpaqueVal (specs : List OpaqueContainerSpec) : Pat → Bool
  | .literal _ => true
  | .tuple ps | .array ps => patOpaqueSafeList specs ps
  | .construct ty _ ps =>
    (match ty with
     | .named nm _ => !isOpaqueEnumName specs nm
     | _ => false) && patOpaqueSafeList specs ps
  | _ => false

mutual

/-- Fail-closed expression safety predicate for opaque container type elimination (`S5-12`):
permits arbitrary pointer passing/struct storage and `.store (.construct s.enumName (some []) s.emptyCtor [])`,
while rejecting:
- any non-empty construction or pattern-match of an eliminated opaque container enum,
- any `.builtin .ptrEq` (whose heap-level pointer equality is not preserved by representation change),
- any unguarded `.load` (only permitting `.load e` when immediately destructured by non-opaque
  constructor/literal/tuple patterns via `match (.load e) { ... }` or `let x = .load e; match x { ... }`,
  so no opaque container pointer can ever be dereferenced into an unboxed value or passed to `.assertEq`). -/
def exprOpaqueSafe (specs : List OpaqueContainerSpec) : Expr → Bool
  | .store (.construct nm targs ctor xs) =>
    match specs.find? (·.enumName == nm) with
    | some s => targs == some [] && ctor == s.emptyCtor && xs.isEmpty
    | none => !isOpaqueEnumName specs nm && exprOpaqueSafeList specs xs
  | .construct nm _ _ xs =>
    !isOpaqueEnumName specs nm && exprOpaqueSafeList specs xs
  | .matchValue (.load e) arms =>
    exprOpaqueSafe specs e && exprOpaqueSafeLoadArms specs arms
  | .letValue (.bind x) (.load e) (.matchValue (.var y) arms) =>
    x == y && exprOpaqueSafe specs e && exprOpaqueSafeLoadArms specs arms
  | .load _ => false
  | .store e | .neg e | .repeat e _ | .index e _ | .slice e _ _
  | .project e _ => exprOpaqueSafe specs e
  | .hint t e _ => tyOpaqueSafeForHint specs t && exprOpaqueSafe specs e
  | .binary _ l r => exprOpaqueSafe specs l && exprOpaqueSafe specs r
  | .builtin op xs =>
    match op with
    | .ptrEq => false
    | .ascribe _ | .debug _ | .assertEq _ => exprOpaqueSafeList specs xs
  | .tuple xs | .array xs | .call _ _ xs => exprOpaqueSafeList specs xs
  | .letValue p val body =>
    patOpaqueSafe specs p && exprOpaqueSafe specs val && exprOpaqueSafe specs body
  | .matchValue scrut arms =>
    exprOpaqueSafe specs scrut && exprOpaqueSafeArms specs arms
  | .literal _ | .var _ => true
  | .constructAs _ _ _ _ | .record _ _ | .update _ _ | .member _ _
  | .global _ _ | .control _ _ => false

def exprOpaqueSafeList (specs : List OpaqueContainerSpec) : List Expr → Bool
  | [] => true
  | x :: xs => exprOpaqueSafe specs x && exprOpaqueSafeList specs xs

def exprOpaqueSafeArms (specs : List OpaqueContainerSpec) : List (Pat × Expr) → Bool
  | [] => true
  | (p, b) :: rest =>
    patOpaqueSafe specs p && exprOpaqueSafe specs b && exprOpaqueSafeArms specs rest

def exprOpaqueSafeLoadArms (specs : List OpaqueContainerSpec) : List (Pat × Expr) → Bool
  | [] => true
  | (p, b) :: rest =>
    patRejectsOpaqueVal specs p && exprOpaqueSafe specs b && exprOpaqueSafeLoadArms specs rest

end

mutual

/-- Single-pass structural rewriter replacing `.store (.construct s.enumName (some []) s.emptyCtor [])`
with `s.emptyCallExpr` (`ContainerPrim::{addr_empty,idx16_empty}<V>()`). -/
def rewriteOpaqueExpr (specs : List OpaqueContainerSpec) : Expr → Expr
  | .store (.construct nm targs ctor xs) =>
    match specs.find? (·.enumName == nm) with
    | some s =>
      if targs == some [] && ctor == s.emptyCtor && xs.isEmpty then
        s.emptyCallExpr
      else
        .store (.construct nm targs ctor (rewriteOpaqueExprList specs xs))
    | none => .store (.construct nm targs ctor (rewriteOpaqueExprList specs xs))
  | .store e => .store (rewriteOpaqueExpr specs e)
  | .load e => .load (rewriteOpaqueExpr specs e)
  | .neg e => .neg (rewriteOpaqueExpr specs e)
  | .repeat e n => .repeat (rewriteOpaqueExpr specs e) n
  | .index e i => .index (rewriteOpaqueExpr specs e) i
  | .slice e a b => .slice (rewriteOpaqueExpr specs e) a b
  | .member e f => .member (rewriteOpaqueExpr specs e) f
  | .project e i => .project (rewriteOpaqueExpr specs e) i
  | .hint t k ch => .hint t (rewriteOpaqueExpr specs k) ch
  | .binary op l r => .binary op (rewriteOpaqueExpr specs l) (rewriteOpaqueExpr specs r)
  | .tuple xs => .tuple (rewriteOpaqueExprList specs xs)
  | .array xs => .array (rewriteOpaqueExprList specs xs)
  | .construct nm targs ctor xs => .construct nm targs ctor (rewriteOpaqueExprList specs xs)
  | .constructAs ps t ctor xs => .constructAs ps t ctor (rewriteOpaqueExprList specs xs)
  | .record h xs => .record h (rewriteOpaqueExprList specs xs)
  | .update ps xs => .update ps (rewriteOpaqueExprList specs xs)
  | .builtin op xs => .builtin op (rewriteOpaqueExprList specs xs)
  | .call nm targs xs => .call nm targs (rewriteOpaqueExprList specs xs)
  | .letValue p val body =>
    .letValue p (rewriteOpaqueExpr specs val) (rewriteOpaqueExpr specs body)
  | .matchValue scrut arms =>
    .matchValue (rewriteOpaqueExpr specs scrut) (rewriteOpaqueArms specs arms)
  | .literal n => .literal n
  | .var x => .var x
  | .global nm targs => .global nm targs
  | .control k b => .control k b

def rewriteOpaqueExprList (specs : List OpaqueContainerSpec) : List Expr → List Expr
  | [] => []
  | x :: xs => rewriteOpaqueExpr specs x :: rewriteOpaqueExprList specs xs

def rewriteOpaqueArms (specs : List OpaqueContainerSpec) : List (Pat × Expr) → List (Pat × Expr)
  | [] => []
  | (p, b) :: rest => (p, rewriteOpaqueExpr specs b) :: rewriteOpaqueArms specs rest

end

/-- Rewrite one `Lower.Fn`'s parameter/result types and empty-container allocations under `specs`. -/
def rewriteOpaqueFn (specs : List OpaqueContainerSpec) (f : Fn) : Fn :=
  { f with
    params := f.params.map fun (nm, ty) => (nm, rewriteOpaqueTy specs ty)
    result := rewriteOpaqueTy specs f.result
    body := rewriteOpaqueExpr specs f.body }

/-- Rewrite an `Aiur.Generic.Program Nat` under `specs`, removing every eliminated opaque container
enum from `enums` and rewriting all remaining enum constructor fields and functions. -/
def rewriteContainerTypesProgram (specs : List OpaqueContainerSpec)
    (prog : Aiur.Generic.Program Nat) : Aiur.Generic.Program Nat :=
  if specs.isEmpty then prog
  else
    let enums' := prog.enums.filterMap fun ed =>
      if specs.any (·.enumName == ed.name) then none
      else some { ed with
        constructors := ed.constructors.map fun c =>
          { c with fields := rewriteOpaqueTyList specs c.fields } }
    { prog with
      enums := enums'
      functions := prog.functions.map (rewriteOpaqueFn specs) }

private def dedupConsistentOpaqueSpecs (xs : List OpaqueContainerSpec) : List OpaqueContainerSpec :=
  let rec go (seen : List String) : List OpaqueContainerSpec → List OpaqueContainerSpec
    | [] => []
    | s :: rest =>
      if seen.contains s.enumName then go seen rest
      else
        let ok := xs.all fun s' => s'.enumName != s.enumName || (s'.kind == s.kind && s'.valTy == s.valTy)
        if ok then s :: go (s.enumName :: seen) rest
        else go (s.enumName :: seen) rest
  go [] xs

/-- Infer consistent `OpaqueContainerSpec` candidates from `(fnDef, op)` pairs against `enums`.
Each candidate requires a boxed non-`Obj` nominal enum with a unique nullary `empty` constructor
and a concrete 1-column `valTy` (`isMonoValTy valTy = true`). -/
def inferOpaqueContainerSpecsFromPairs (enums : List Aiur.Generic.EnumDecl)
    (pairs : List (Fn × ContainerPrimOp)) : List OpaqueContainerSpec :=
  let raw := pairs.filterMap fun (fnDef, op) =>
    if !fnDef.typeParams.isEmpty then none
    else
      let kind? : Option OpaqueContainerKind :=
        match op.family with
        | .addrMap => some .radixMap
        | .idx16Table => some .idx16Table
        | .idxTable => none
      match kind? with
      | none => none
      | some kind =>
        let containerTy? : Option Lower.Ty :=
          match op with
          | .addrEmpty | .idx16Empty => none
          | _ => fnDef.params[0]?.map Prod.snd
        match containerTy? with
        | some (Aiur.Generic.Ty.ptr (Aiur.Generic.Ty.named enumName [])) =>
          if hasDoubleColon enumName.toList || enumName == "Obj" || enumName.toList.contains '<' then
            none
          else
            match enums.find? (·.name == enumName) with
            | some ed =>
              if !ed.typeParams.isEmpty then none
              else
                match ed.constructors.filter (·.fields.isEmpty) with
                | [cEmpty] =>
                  match inferContainerValTy? enums op (fnDef.params.map Prod.snd) fnDef.result with
                  | some valTy =>
                    if isMonoValTy valTy && !tyMentionsOpaque enumName valTy then
                      some { enumName, emptyCtor := cEmpty.name, kind, valTy }
                    else none
                  | none => none
                | _ => none
            | none => none
        | _ => none
  let deduped := dedupConsistentOpaqueSpecs raw
  deduped.filter fun s =>
    !deduped.any (fun s' => tyMentionsOpaque s'.enumName s.valTy)

/-- Infer `OpaqueContainerSpec` candidates from active `ContainerPrimBinding`s against `(enums, fns)`. -/
def inferOpaqueContainerSpecs (enums : List Aiur.Generic.EnumDecl) (fns : List Fn)
    (active : List ContainerPrimBinding) : List OpaqueContainerSpec :=
  let pairs := active.filterMap fun b =>
    (fns.find? (·.name == b.fnName)).map fun f => (f, b.op)
  inferOpaqueContainerSpecsFromPairs enums pairs

/-- Fail-closed eligibility predicate verifying that opaque container `s` can be safely
eliminated across `prog` (with reachable function set `reachFns`, bound op names `boundNames`,
and entrypoint names `roots`). -/
def canElimOpaqueContainer (s : OpaqueContainerSpec) (prog : Aiur.Generic.Program Nat)
    (reachFns : List Fn) (boundNames : List String) (roots : List String) : Bool :=
  !hasDoubleColon s.enumName.toList &&
  s.enumName != "Obj" &&
  !s.enumName.toList.contains '<' &&
  isMonoValTy s.valTy &&
  !tyMentionsOpaque s.enumName s.valTy &&
  (match prog.enums.find? (·.name == s.enumName) with
   | some ed =>
     ed.typeParams.isEmpty &&
     (ed.constructors.filter (·.fields.isEmpty)).map (·.name) == [s.emptyCtor]
   | none => false) &&
  prog.enums.all (fun ed =>
    ed.name == s.enumName ||
    ed.constructors.all (fun c => !tyHasUnboxedOpaqueList s.enumName c.fields)) &&
  reachFns.all (fun f =>
    (!(roots.contains f.name || f.name.startsWith "main")) ||
    (!tyMentionsOpaque s.enumName f.result &&
     f.params.all (fun p => !tyMentionsOpaque s.enumName p.2))) &&
  reachFns.all (fun f =>
    boundNames.contains f.name ||
    (!tyHasUnboxedOpaque s.enumName f.result &&
     f.params.all (fun p => !tyHasUnboxedOpaque s.enumName p.2) &&
     exprOpaqueSafe [s] f.body))

/-- Deduplicate opaque container specs by `targetCoreEnum` (preserving first occurrence),
guaranteeing `((dedupTargetCoreEnums specs).map (·.targetCoreEnum)).Nodup` by construction (`S5-12`). -/
def dedupTargetCoreEnums (specs : List OpaqueContainerSpec) : List OpaqueContainerSpec :=
  let rec go (seen : List String) : List OpaqueContainerSpec → List OpaqueContainerSpec
    | [] => []
    | s :: rest =>
      if seen.contains s.targetCoreEnum then go seen rest
      else s :: go (s.targetCoreEnum :: seen) rest
  go [] specs

theorem dedupTargetCoreEnums_nodup (specs : List OpaqueContainerSpec) :
    ((dedupTargetCoreEnums specs).map (·.targetCoreEnum)).Nodup := by
  have hgo : ∀ (seen : List String) (xs : List OpaqueContainerSpec),
      (∀ t ∈ (dedupTargetCoreEnums.go seen xs).map (·.targetCoreEnum), t ∉ seen) ∧
      ((dedupTargetCoreEnums.go seen xs).map (·.targetCoreEnum)).Nodup := by
    intro seen xs
    induction xs generalizing seen with
    | nil => simp [dedupTargetCoreEnums.go]
    | cons s rest ih =>
      unfold dedupTargetCoreEnums.go
      cases hmem : seen.contains s.targetCoreEnum with
      | true =>
        simp only [↓reduceIte]
        exact ih seen
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.nodup_cons]
        have ⟨hNotSeen, hNd⟩ := ih (s.targetCoreEnum :: seen)
        have hsNotIn : s.targetCoreEnum ∉ seen := by
          intro h
          have : seen.contains s.targetCoreEnum = true := by simp [h]
          rw [this] at hmem
          cases hmem
        refine ⟨?_, ?_, hNd⟩
        · intro t ht
          rcases List.mem_cons.mp ht with rfl | htl
          · exact hsNotIn
          · exact fun h => hNotSeen t htl (List.mem_cons_of_mem _ h)
        · intro h
          exact hNotSeen s.targetCoreEnum h List.mem_cons_self
  exact (hgo [] specs).2

/-- Fixed-point preview filter for opaque container elimination (`S5-12`):
iterates reachability-based `canElimOpaqueContainer` filtering and `targetCoreEnum` deduplication
until the candidate set stabilizes, preventing dropping one spec from invalidating another spec
and guaranteeing `targetCoreEnum` uniqueness by construction. -/
def filterGoodOpaqueSpecs (active : List ContainerPrimBinding) (inlineOps : Bool)
    (prog : Aiur.Generic.Program Nat) (effectiveRoots : List String)
    (specs : List OpaqueContainerSpec) : List OpaqueContainerSpec :=
  let boundNames := active.map (·.fnName)
  let rec loop : Nat → List OpaqueContainerSpec → List OpaqueContainerSpec
    | 0, _ => []
    | _ + 1, [] => []
    | fuel + 1, cur =>
      let previewProg := rewriteContainerTypesProgram cur prog
      let previewFns := previewProg.functions.map fun f =>
        lowerContainerPrimFn active inlineOps f previewProg.enums
      let reachNames := (pruneUnreachable effectiveRoots previewFns).map (·.name)
      let reachOrigFns := prog.functions.filter fun f => reachNames.contains f.name
      let next := dedupTargetCoreEnums (cur.filter fun s =>
        canElimOpaqueContainer s prog reachOrigFns boundNames effectiveRoots)
      if next.length == cur.length then next
      else loop fuel next
  loop (specs.length + 1) specs

theorem filterGoodOpaqueSpecs_target_nodup (active : List ContainerPrimBinding) (inlineOps : Bool)
    (prog : Aiur.Generic.Program Nat) (effectiveRoots : List String)
    (specs : List OpaqueContainerSpec) :
    ((filterGoodOpaqueSpecs active inlineOps prog effectiveRoots specs).map (·.targetCoreEnum)).Nodup := by
  unfold filterGoodOpaqueSpecs
  dsimp only
  have hloop : ∀ (fuel : Nat) (cur : List OpaqueContainerSpec),
      ((filterGoodOpaqueSpecs.loop active inlineOps prog effectiveRoots
          (active.map (·.fnName)) fuel cur).map (·.targetCoreEnum)).Nodup := by
    intro fuel
    induction fuel with
    | zero => intro _; simp [filterGoodOpaqueSpecs.loop]
    | succ fuel ih =>
      intro cur
      cases cur with
      | nil => simp [filterGoodOpaqueSpecs.loop]
      | cons s rest =>
        unfold filterGoodOpaqueSpecs.loop
        dsimp only
        split
        · exact dedupTargetCoreEnums_nodup _
        · exact ih _
  exact hloop (specs.length + 1) specs

/-- Apply `lowerContainerPrimOps` (with automatic opaque boxed-container elimination
`&Prog::D<id> → &ContainerPrim::{RadixNode,Idx16Node}<V>` whenever eligible) to a
`TypedLower.LoweredProgram` and recompute its minimal `TableTier`. -/
def lowerContainerPrimProgram (cfg : ContainerPrimConfig) (lp : LoweredProgram) : LoweredProgram :=
  let cfg' := if cfg.enums.isEmpty then { cfg with enums := lp.program.enums } else cfg
  let active := activeContainerPrimBindings cfg'
  if active.isEmpty then lp
  else
    let candSpecs := inferOpaqueContainerSpecs lp.program.enums lp.program.functions active
    let effectiveRoots : List String :=
      match cfg'.pruneRoots with
      | some roots => roots
      | none =>
        if lp.exportReps.isEmpty then
          (lp.program.functions.filter (·.name.startsWith "main")).map (·.name)
        else
          (List.range lp.exportReps.length).map Lower.entryName
    let goodSpecs :=
      if candSpecs.isEmpty || effectiveRoots.isEmpty then []
      else filterGoodOpaqueSpecs active cfg'.inlineOps lp.program effectiveRoots candSpecs
    if goodSpecs.isEmpty then
      let fns' := lowerContainerPrimOps cfg' lp.program.functions
      let tier' := FieldLower.computeTier fns'
      { lp with
        program := { lp.program with functions := fns' }
        tier := tier' }
    else
      let prog1 := rewriteContainerTypesProgram goodSpecs lp.program
      let cfg1 : ContainerPrimConfig :=
        { cfg' with enums := prog1.enums, pruneRoots := some effectiveRoots }
      let fns' := lowerContainerPrimOps cfg1 prog1.functions
      let tier' := FieldLower.computeTier fns'
      { lp with
        program := { prog1 with functions := fns' }
        tier := tier' }

private def gkeySourceCId? : IxCC.Key.GKey → Option IxCC.Src.CId
  | .const c _ | .byName c _ => some c
  | .spec g _ | .worker g _ | .entry g _ => gkeySourceCId? g
  | .recStar _ _ | .wrapper _ _ | .lam _ _ | .dispatch _ => none

private def funAddress? (src : IxCC.Src.Program) (fd : IxCC.Fir.Fun) :
    Option IxCC.Ixon.Address :=
  (gkeySourceCId? fd.key).bind fun cid => (src.entry? cid).map (·.addr)

/-- Resolve all `@[circuit_intrinsic "ixvm.{table,map}.*"]` directives from a resolved
`Schedule.CircuitSchedule` into concrete monomorphic `ContainerPrimBinding`s against `fns` and
`enums` (including opaque boxed `Prog::D<id>` containers eligible for representation elimination).
Rejects `Prog::Obj` value types fail-closed (`isMonoValTy`). Only canonical-ABI functions are
marked `canInline := true`; enum-adapted wrappers stay shared chips. -/
def resolveContainerPrimBindings (src : IxCC.Src.Program) (P : IxCC.Fir.Program)
    (resolvedSched : Schedule.CircuitSchedule) (fns : List Fn)
    (enums : List Aiur.Generic.EnumDecl := []) : List ContainerPrimBinding :=
  let rawEntries : List (String × ContainerPrimOp × Fn) :=
    P.funList.filterMap fun (fid, fd) => do
      let fs := resolvedSched.forFun fid (funAddress? src fd)
      let intrName ← fs.intrinsic
      let op ← ContainerPrimOp.ofIntrinsicName? intrName
      let nm := funName fid
      let fnDef ← fns.find? (·.name == nm)
      if fnDef.typeParams.isEmpty then some (nm, op, fnDef) else none
  let specs := inferOpaqueContainerSpecsFromPairs enums (rawEntries.map fun (_, op, f) => (f, op))
  let enumsRew :=
    if specs.isEmpty then enums
    else enums.filterMap fun ed =>
      if specs.any (·.enumName == ed.name) then none
      else some { ed with
        constructors := ed.constructors.map fun c =>
          { c with fields := rewriteOpaqueTyList specs c.fields } }
  rawEntries.filterMap fun (nm, op, fnDef) => do
    let paramsRew := fnDef.params.map fun (p, ty) => (p, rewriteOpaqueTy specs ty)
    let resRew := rewriteOpaqueTy specs fnDef.result
    let valTy ← inferContainerValTy? enumsRew op (paramsRew.map Prod.snd) resRew
    if (containerPrimOpBody op valTy paramsRew resRew enumsRew).isSome then
      let isCanonical :=
        paramsRew.map Prod.snd == op.canonicalParamTys valTy &&
        resRew == op.canonicalResultTy valTy
      some { fnName := nm, op, valTy, canInline := isCanonical }
    else none

/-- Fail-closed validation: verify every function carrying an enabled
`@[circuit_intrinsic "ixvm.{table,map}.*"]` directive has a concrete monomorphic value type
(`isMonoValTy = true`, never `Prog::Obj`) and matches `containerPrimOpBody` (after opaque
container type rewriting when applicable). -/
def validateContainerPrimBindings (src : IxCC.Src.Program) (P : IxCC.Fir.Program)
    (resolvedSched : Schedule.CircuitSchedule) (fns : List Fn)
    (enums : List Aiur.Generic.EnumDecl)
    (enableIdxTable enableIdx16Table enableAddrMap : Bool := true) : Except String Unit := do
  let rawPairs : List (Fn × ContainerPrimOp) :=
    P.funList.filterMap fun (fid, fd) => do
      let fs := resolvedSched.forFun fid (funAddress? src fd)
      let intrName ← fs.intrinsic
      let op ← ContainerPrimOp.ofIntrinsicName? intrName
      let enabled := match op.family with
        | .idxTable => enableIdxTable
        | .idx16Table => enableIdx16Table
        | .addrMap => enableAddrMap
      if !enabled then none
      else
        let fnDef ← fns.find? (·.name == funName fid)
        if fnDef.typeParams.isEmpty then some (fnDef, op) else none
  let specs := inferOpaqueContainerSpecsFromPairs enums rawPairs
  let enumsRew :=
    if specs.isEmpty then enums
    else enums.filterMap fun ed =>
      if specs.any (·.enumName == ed.name) then none
      else some { ed with
        constructors := ed.constructors.map fun c =>
          { c with fields := rewriteOpaqueTyList specs c.fields } }
  for (fid, fd) in P.funList do
    let fs := resolvedSched.forFun fid (funAddress? src fd)
    if let some intrName := fs.intrinsic then
      if let some op := ContainerPrimOp.ofIntrinsicName? intrName then
        let enabled := match op.family with
          | .idxTable => enableIdxTable
          | .idx16Table => enableIdx16Table
          | .addrMap => enableAddrMap
        if enabled then
          let nm := funName fid
          match fns.find? (·.name == nm) with
          | none =>
            throw s!"container primitive intrinsic '{intrName}' on {nm}: lowered function missing"
          | some fnDef =>
            if !fnDef.typeParams.isEmpty then
              throw s!"container primitive intrinsic '{intrName}' on {nm}: generic function unsupported"
            let paramsRew := fnDef.params.map fun (p, ty) => (p, rewriteOpaqueTy specs ty)
            let resRew := rewriteOpaqueTy specs fnDef.result
            match inferContainerValTy? enumsRew op (paramsRew.map Prod.snd) resRew with
            | none =>
              throw s!"container primitive intrinsic '{intrName}' on {nm}: value type is not a \
                monomorphic 1-column rep (params={reprStr fnDef.params}, result={reprStr fnDef.result})"
            | some valTy =>
              if (containerPrimOpBody op valTy paramsRew resRew enumsRew).isNone then
                throw s!"container primitive intrinsic '{intrName}' on {nm} failed signature match \
                  for valTy={reprStr valTy}: params={reprStr paramsRew}, result={reprStr resRew}"


/-! ## Section 4: Demand-Driven Deduplicated Multi-Field Linker & World Check -/

mutual

private def exprHasPrefix (pfx : String) : Expr → Bool
  | .call nm _ xs => nm.startsWith pfx || exprListHasPrefix pfx xs
  | .global nm _ => nm.startsWith pfx
  | .literal _ | .var _ | .control _ _ => false
  | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
  | .record _ xs | .update _ xs | .builtin _ xs => exprListHasPrefix pfx xs
  | .repeat x _ | .index x _ | .slice x _ _ | .member x _ | .project x _
  | .store x | .load x | .hint _ x _ | .neg x => exprHasPrefix pfx x
  | .letValue _ x b | .binary _ x b => exprHasPrefix pfx x || exprHasPrefix pfx b
  | .matchValue x arms => exprHasPrefix pfx x || armsHasPrefix pfx arms

private def exprListHasPrefix (pfx : String) : List Expr → Bool
  | [] => false
  | x :: xs => exprHasPrefix pfx x || exprListHasPrefix pfx xs

private def armsHasPrefix (pfx : String) : List (Pat × Expr) → Bool
  | [] => false
  | (_, b) :: rest => exprHasPrefix pfx b || armsHasPrefix pfx rest

end

mutual

private def tyHasPrefix (pfx : String) : Lower.Ty → Bool
  | .named nm args => nm.startsWith pfx || tyListHasPrefix pfx args
  | .tuple ts => tyListHasPrefix pfx ts
  | .array t _ | .ptr t => tyHasPrefix pfx t
  | _ => false

private def tyListHasPrefix (pfx : String) : List Lower.Ty → Bool
  | [] => false
  | t :: ts => tyHasPrefix pfx t || tyListHasPrefix pfx ts

end

private def fnHasPrefix (pfx : String) (f : Fn) : Bool :=
  exprHasPrefix pfx f.body ||
  tyHasPrefix pfx f.result ||
  f.params.any (fun p => tyHasPrefix pfx p.2)

/-- True iff any function in `fns` references `ContainerPrim::*`. -/
def usesContainerPrimLibrary (fns : List Fn) : Bool :=
  fns.any (fnHasPrefix "ContainerPrim::")

/-- Deduplicated `Aiur.Modules.Program Nat` composition extending
`KernelPrimLink.linkedProgramWithKernelPrimNat` with demand-linked
`Aiur.Library.Option.declarations` and `ContainerPrimSpec.containerPrimModule`
(reusing ONLY existing `UInt8` tables; zero extra `UInt32`/`UInt64` linkage unless already demanded). -/
def linkedProgramWithContainerPrimNat (cfg : LinkConfig) (lp : LoweredProgram)
    (forceContainerPrim : Bool := false) (forceKernelPrim : Bool := false) :
    Aiur.Modules.Program Nat :=
  let prog := match cfg.aliasSpec? with
    | some spec => spec.prog
    | none => lp.program
  let fns := prog.functions
  let needContainerPrim := forceContainerPrim || usesContainerPrimLibrary fns
  let needKernelPrim := forceKernelPrim || usesKernelPrimLibrary fns
  let needBlake3 := cfg.linkBlake3 || usesBlake3Library fns
  let needGoldilocks := cfg.emulateGoldilocks || usesGoldilocksLibrary fns
  let needStarkIO := cfg.witnessIO || usesStarkIOLibrary fns
  let needKzgIO := cfg.witnessIO || usesKzgIOLibrary fns
  let needIxvmIO := cfg.witnessIO || usesIxvmIOLibrary fns
  let needOptions := needContainerPrim || fns.any (fnHasPrefix "Options::")
  let needBytes := needContainerPrim || needKernelPrim || needBlake3 || needStarkIO ||
    needKzgIO || needIxvmIO || fns.any (fnHasPrefix "Bytes::")
  let needLists := needBytes || needContainerPrim || needKernelPrim || needBlake3 ||
    needStarkIO || needKzgIO || needIxvmIO || fns.any (fnHasPrefix "Lists::")
  let needU64 := lp.tier == .u64 || needKernelPrim || needBlake3
  let needU32 := lp.tier == .u32 || needU64 || needKzgIO || needIxvmIO
  let needU8 := needU32 || needGoldilocks || needBytes || needStarkIO || needIxvmIO
  let needU8Byte := lp.tier == .byte256
  let needFields := FieldLower.usesFieldsLibrary fns || needBlake3 || needGoldilocks
  let acc : Aiur.Modules.Program Nat := {}
  let acc := if needU8Byte then acc.append TypedLower.u8ByteModule else acc
  let acc := if needU8 then acc.append Aiur.Library.U8.source else acc
  let acc := if needU32 then acc.append Aiur.Library.U32.declarations else acc
  let acc := if needU64 then acc.append Aiur.Library.U64.declarations else acc
  let acc := if needOptions then acc.append Aiur.Library.Option.declarations else acc
  let acc := if needLists then acc.append Aiur.Library.List.declarations else acc
  let acc := if needFields then acc.append Aiur.Library.Field.declarations else acc
  let acc := if needBytes then acc.append Aiur.Library.Bytes.declarations else acc
  let acc := if needBlake3 then acc.append Aiur.Library.Blake3.declarations else acc
  let acc := if needGoldilocks then
    acc.append (if cfg.emulateGoldilocks then Aiur.Library.Field.Goldilocks.Emulated.declarations
                else Aiur.Library.Field.Goldilocks.declarations)
    else acc
  let acc := if needStarkIO then acc.append WitnessIO.starkIOModule else acc
  let acc := if needKzgIO then acc.append WitnessIO.kzgIOModule else acc
  let acc := if needIxvmIO then acc.append WitnessIO.ixvmIOModule else acc
  let acc := if needKernelPrim then acc.append KernelPrimSpec.kernelPrimModule else acc
  let acc := if needContainerPrim then acc.append containerPrimModule else acc
  let progMod : Aiur.Modules.Program Nat :=
    { modules := [{ name := moduleName, body := .definitions { program := prog } }] }
  let acc := acc.append progMod
  match cfg.aliasSpec?.bind (·.extraModule?) with
  | some extraMod => acc.append { modules := [extraMod] }
  | none => acc

/-- Specialize `linkedProgramWithContainerPrimNat` over any prime field `F`
(Goldilocks, BN254 `Fr`, BLS12-381 `Fr`, or arbitrary `ZMod p`). -/
def linkedProgramWithContainerPrim (F : Type) [NatCast F] (cfg : LinkConfig)
    (lp : LoweredProgram) (forceContainerPrim : Bool := false)
    (forceKernelPrim : Bool := false) : Aiur.Modules.Program F :=
  (linkedProgramWithContainerPrimNat cfg lp forceContainerPrim forceKernelPrim).toField F

/-- Executable world check extending `KernelPrimLink.checkKernelPrimLinkedWorld` with
demand-gated `ContainerPrimSpec.checkContainerPrimWorld`. -/
def checkContainerPrimLinkedWorld {F : Type} [Field F] [DecidableEq F]
    (s : Aiur.Generic.Source F) (lp : LoweredProgram)
    (aliasSpec? : Option AliasSpec := none) : Bool :=
  checkKernelPrimLinkedWorld s lp aliasSpec? &&
  (!usesContainerPrimLibrary lp.program.functions || checkContainerPrimWorld s)


end IxCC.AiurBackend.ContainerPrimLink
