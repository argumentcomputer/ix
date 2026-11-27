import IxCCAiur.FieldLower
import IxCCAiur.FieldLowerProof
import IxCCAiur.WitnessIO
import IxCCAiur.Blake3Spec
import Aiur.Library.Field.Goldilocks
import Aiur.Library.Field.Goldilocks.Emulated
import Aiur.Library.Blake3
import Aiur.Library.Blake3.Goldilocks
import Aiur.Library.Blake3.BN254

/-! # Certified Compression Intrinsic Lowering, Multi-Field Linking & Custom Entry Aliasing

Extends `IxCCAiur`'s `@[circuit_intrinsic "..."]` lowering pipeline (building on
`FieldLower`, `Blake3Spec`, and `WitnessIO`) for production recursive compression
verifiers (`CompressWrap`, `CompressGL`, `CompressNarrowFixed`, `CompressFinalNarrow`):

1. **Compression intrinsic taxonomy (`CompressionOp`)**:
   - Ambient field ops `field.{add,sub,mul,neg,inv,div,is_zero,eq}` (delegated to
     `FieldLower`),
   - Native / Emulated Goldilocks field ops
     `goldilocks.{add,sub,mul,neg,inv,is_zero,eq,ext_add,ext_sub,ext_mul,ext_inv}`
     lowering to `Goldilocks::*` (linking `Aiur.Library.Field.Goldilocks` natively on
     Goldilocks, or `Aiur.Library.Field.Goldilocks.Emulated` on BN254 / BLS12-381
     when `--emulate-goldilocks` is enabled),
   - BLAKE3 block / stream ops `blake3.{compress_init,hash,pack_digest}` linking
     `Aiur.Library.Blake3` (certified by `IxCCAiur.Blake3Spec`),
   - Witness-stream channel ops `stark.io.{read_channel,read_byte_stream}` and
     `kzg.io.{read_channel,sized_channel}` lowering to `WitnessIO`'s checked
     `StarkIO::*` and `KzgIO::*` readers.
2. **Multi-field Goldilocks emulation bounds (`bls12381_emulated_product_bound`,
   `bls12381_emulated_reduction_bound`)**:
   Proves that `Aiur.Library.Field.Goldilocks.Emulated` never wraps in `BLS12-381 Fr`
   (complementing `Aiur.Library.Field.Goldilocks.Emulated.product_bound` /
   `reduction_bound` for `BN254 Fr`).
3. **Plainness preservation (`compressionOp_plain`, `lowerCompressionOps_plain`)**:
   Proves every lowered intrinsic expression and transformed function body preserves
   `Lower.isPlainExpr = true`.
4. **Custom entry-point aliasing (`aliasEntry`, `--entry-name`, `--assert-ok`) &
   certified backward soundness (`aliasEntry_sound`, `aliasEntry_sound_of_check`)**:
   Exports any lowered `Prog::main<i>` under a custom qualified name (e.g.
   `CompressWrap::verify_root`, `CompressGL::verify_root`,
   `CompressNarrowFixed::step_v1`, `CompressFinalNarrow::verify_accumulator_v1`)
   with an optional `assert_eq!(result, 1)` unit-returning ABI adapter, keeping
   `Prog::main<i>` intact and proving exact backward equivalence.
5. **Deduplicated multi-field linker (`linkedProgramWith`)**:
   Demand-links `U8Byte`, `UInt8`, `UInt32`, `UInt64`, `Lists`, `Fields`, `Bytes`,
   `Blake3`, `Goldilocks` (native or emulated), `StarkIO`, `KzgIO`, `Prog`, and any
   custom entry module without duplicate module or signature declarations over
   Goldilocks, BN254 `Fr`, or BLS12-381 `Fr`.

Pure Lean 4, strictly total (zero `partial`), zero `sorry`, zero `native_decide`,
zero `bv_decide`. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.CompressionIntrinsics

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open IxCC.AiurBackend.Lower
  (Expr Pat Fn moduleName qualified funName entryName
   vE litE letE callE hasDoubleColon allDistinct allDistinct_iff_nodup
   isPlainExpr isPlainList isPlainArms isPlainExpr_map)
open IxCC.AiurBackend.TypedRep (TableTier)
open IxCC.AiurBackend.TypedLower (LoweredProgram)
open IxCC.AiurBackend.InlineFuse (pruneUnreachable)
open IxCC.AiurBackend.FieldLower
  (FieldOp fieldOpExpr fieldOpBody allFieldParams usesFieldsLibrary checkFieldsIsZero
   isPlainExpr_fieldOpExpr isPlainExpr_fieldOpBody)
open IxCC.AiurBackend.Gadgets
  (WorldHasFn evalFn_plain_inv evalExpr_var_inv evalExpr_literal_inv)

/-! ## Section 1: Compression Intrinsic Taxonomy (`CompressionOp`) -/

/-- Native or emulated Goldilocks base and cubic-extension field operations. -/
inductive GoldilocksOp where
  | add
  | sub
  | mul
  | neg
  | inv
  | isZero
  | eq
  | extAdd
  | extSub
  | extMul
  | extInv
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Parse `@[circuit_intrinsic "goldilocks.*"]` into a `GoldilocksOp`. -/
def GoldilocksOp.ofIntrinsicName? : String → Option GoldilocksOp
  | "goldilocks.add" => some .add
  | "goldilocks.sub" => some .sub
  | "goldilocks.mul" => some .mul
  | "goldilocks.neg" => some .neg
  | "goldilocks.inv" => some .inv
  | "goldilocks.is_zero" => some .isZero
  | "goldilocks.eq" => some .eq
  | "goldilocks.ext_add" => some .extAdd
  | "goldilocks.ext_sub" => some .extSub
  | "goldilocks.ext_mul" => some .extMul
  | "goldilocks.ext_inv" => some .extInv
  | _ => none

/-- Canonical `@[circuit_intrinsic "..."]` name of a `GoldilocksOp`. -/
def GoldilocksOp.intrinsicName : GoldilocksOp → String
  | .add => "goldilocks.add"
  | .sub => "goldilocks.sub"
  | .mul => "goldilocks.mul"
  | .neg => "goldilocks.neg"
  | .inv => "goldilocks.inv"
  | .isZero => "goldilocks.is_zero"
  | .eq => "goldilocks.eq"
  | .extAdd => "goldilocks.ext_add"
  | .extSub => "goldilocks.ext_sub"
  | .extMul => "goldilocks.ext_mul"
  | .extInv => "goldilocks.ext_inv"

/-- Target qualified function name in `Goldilocks` (shared by both
`Aiur.Library.Field.Goldilocks` and `Aiur.Library.Field.Goldilocks.Emulated`). -/
def GoldilocksOp.qualifiedCall : GoldilocksOp → String
  | .add => "Goldilocks::gl_add"
  | .sub => "Goldilocks::gl_sub"
  | .mul => "Goldilocks::gl_mul"
  | .neg => "Goldilocks::gl_neg"
  | .inv => "Goldilocks::gl_inverse"
  | .isZero => "Goldilocks::gl_is_zero"
  | .eq => "Goldilocks::gl_eq"
  | .extAdd => "Goldilocks::eg_add"
  | .extSub => "Goldilocks::eg_sub"
  | .extMul => "Goldilocks::eg_mul"
  | .extInv => "Goldilocks::eg_inverse"

/-- Operand arity of a `GoldilocksOp` (counting each `ExtGoldilocks = [Field; 3]` as 1). -/
def GoldilocksOp.arity : GoldilocksOp → Nat
  | .add | .sub | .mul | .eq | .extAdd | .extSub | .extMul => 2
  | .neg | .inv | .isZero | .extInv => 1

/-- True iff `op` operates on cubic extension elements `ExtGoldilocks = [Field; 3]`. -/
def GoldilocksOp.isExt : GoldilocksOp → Bool
  | .extAdd | .extSub | .extMul | .extInv => true
  | _ => false

/-- BLAKE3 block and stream operations backed by `Aiur.Library.Blake3` + `Blake3Spec`. -/
inductive Blake3Op where
  | compressInit
  | hash
  | hashWords
  | packDigest
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Parse `@[circuit_intrinsic "blake3.*"]` into a `Blake3Op`. -/
def Blake3Op.ofIntrinsicName? : String → Option Blake3Op
  | "blake3.compress_init" => some .compressInit
  | "blake3.hash" => some .hash
  | "blake3.hash_words" => some .hashWords
  | "blake3.pack_digest" => some .packDigest
  | _ => none

/-- Canonical `@[circuit_intrinsic "..."]` name of a `Blake3Op`. -/
def Blake3Op.intrinsicName : Blake3Op → String
  | .compressInit => "blake3.compress_init"
  | .hash => "blake3.hash"
  | .hashWords => "blake3.hash_words"
  | .packDigest => "blake3.pack_digest"

/-- Target qualified function name in `Aiur.Library.Blake3`. -/
def Blake3Op.qualifiedCall : Blake3Op → String
  | .compressInit => "Blake3::compress_init"
  | .hash => "Blake3::hash"
  | .hashWords => "Blake3::hash"
  | .packDigest => "Blake3::pack_digest"

/-- Operand arity of a `Blake3Op`. -/
def Blake3Op.arity : Blake3Op → Nat
  | .compressInit => 5
  | .hash | .hashWords | .packDigest => 1

/-- Checked witness-stream channel operations backed by `IxCCAiur.WitnessIO`. -/
inductive WitnessOp where
  | starkReadChannel
  | starkReadByteStream
  | kzgReadChannel
  | kzgSizedChannel
  | ixvmReadClaim
  | ixvmReadChannel
  | ixvmReadTag
  | ixvmReadStream
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Parse `@[circuit_intrinsic "stark.io.*"]` / `"kzg.io.*"` / `"ixvm.io.*"` into a `WitnessOp`. -/
def WitnessOp.ofIntrinsicName? : String → Option WitnessOp
  | "stark.io.read_channel" => some .starkReadChannel
  | "stark.io.read_byte_stream" => some .starkReadByteStream
  | "kzg.io.read_channel" => some .kzgReadChannel
  | "kzg.io.sized_channel" => some .kzgSizedChannel
  | "ixvm.io.read_claim" => some .ixvmReadClaim
  | "ixvm.io.read_channel" => some .ixvmReadChannel
  | "ixvm.io.read_tag" => some .ixvmReadTag
  | "ixvm.io.read_stream" => some .ixvmReadStream
  | _ => none

/-- Canonical `@[circuit_intrinsic "..."]` name of a `WitnessOp`. -/
def WitnessOp.intrinsicName : WitnessOp → String
  | .starkReadChannel => "stark.io.read_channel"
  | .starkReadByteStream => "stark.io.read_byte_stream"
  | .kzgReadChannel => "kzg.io.read_channel"
  | .kzgSizedChannel => "kzg.io.sized_channel"
  | .ixvmReadClaim => "ixvm.io.read_claim"
  | .ixvmReadChannel => "ixvm.io.read_channel"
  | .ixvmReadTag => "ixvm.io.read_tag"
  | .ixvmReadStream => "ixvm.io.read_stream"

/-- Target qualified function name in `StarkIO` / `KzgIO` / `IxVMIO` (`WitnessIO`). -/
def WitnessOp.qualifiedCall : WitnessOp → String
  | .starkReadChannel => "StarkIO::read_channel"
  | .starkReadByteStream => "StarkIO::read_byte_stream"
  | .kzgReadChannel => "KzgIO::read_stream"
  | .kzgSizedChannel => "KzgIO::sized_channel"
  | .ixvmReadClaim => "IxVMIO::read_claim"
  | .ixvmReadChannel => "IxVMIO::read_info"
  | .ixvmReadTag => "IxVMIO::read_tag"
  | .ixvmReadStream => "IxVMIO::read_stream"

/-- Operand arity of a `WitnessOp`. -/
def WitnessOp.arity : WitnessOp → Nat
  | .starkReadChannel | .kzgReadChannel | .kzgSizedChannel => 1
  | .ixvmReadChannel | .ixvmReadTag => 2
  | .starkReadByteStream | .ixvmReadStream => 3
  | .ixvmReadClaim => 8

/-- True iff `op` targets `IxVMIO::*`. -/
def WitnessOp.isIxvm : WitnessOp → Bool
  | .ixvmReadClaim | .ixvmReadChannel | .ixvmReadTag | .ixvmReadStream => true
  | _ => false

/-- Unified compression-verifier intrinsic taxonomy covering ambient prime-field
ops, native/emulated Goldilocks base & cubic-extension ops, BLAKE3 compression &
hashing ops, and checked STARK/KZG witness-stream channel readers. -/
inductive CompressionOp where
  | field (op : FieldOp)
  | goldilocks (op : GoldilocksOp)
  | blake3 (op : Blake3Op)
  | witness (op : WitnessOp)
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Parse any `@[circuit_intrinsic "..."]` name into a `CompressionOp`. -/
def CompressionOp.ofIntrinsicName? (name : String) : Option CompressionOp :=
  match FieldOp.ofIntrinsicName? name with
  | some op => some (.field op)
  | none =>
    match GoldilocksOp.ofIntrinsicName? name with
    | some op => some (.goldilocks op)
    | none =>
      match Blake3Op.ofIntrinsicName? name with
      | some op => some (.blake3 op)
      | none =>
        (WitnessOp.ofIntrinsicName? name).map .witness

/-- Canonical `@[circuit_intrinsic "..."]` name of a `CompressionOp`. -/
def CompressionOp.intrinsicName : CompressionOp → String
  | .field op => op.intrinsicName
  | .goldilocks op => op.intrinsicName
  | .blake3 op => op.intrinsicName
  | .witness op => op.intrinsicName

/-- Primary operand arity of a `CompressionOp`. -/
def CompressionOp.arity : CompressionOp → Nat
  | .field op => op.arity
  | .goldilocks op => op.arity
  | .blake3 op => op.arity
  | .witness op => op.arity

theorem CompressionOp.ofIntrinsicName_intrinsicName (op : CompressionOp) :
    CompressionOp.ofIntrinsicName? op.intrinsicName = some op := by
  cases op with
  | field fop => cases fop <;> rfl
  | goldilocks gop => cases gop <;> rfl
  | blake3 bop => cases bop <;> rfl
  | witness wop => cases wop <;> rfl

/-! ## Section 2: Emulated Goldilocks No-Wrap Bounds for BN254 `Fr` & BLS12-381 `Fr` -/

/-- No-wrap product bound for emulated Goldilocks multiplication in `BN254 Fr`. -/
theorem bn254_emulated_product_bound :
    (Aiur.Library.Field.Goldilocks.Emulated.modulus - 1) ^ 2 <
      Aiur.Library.Field.BN254.modulus :=
  Aiur.Library.Field.Goldilocks.Emulated.product_bound

/-- No-wrap Euclidean reduction bound for emulated Goldilocks in `BN254 Fr`. -/
theorem bn254_emulated_reduction_bound :
    (2 ^ 64 - 1) * Aiur.Library.Field.Goldilocks.Emulated.modulus +
      (Aiur.Library.Field.Goldilocks.Emulated.modulus - 1) <
      Aiur.Library.Field.BN254.modulus :=
  Aiur.Library.Field.Goldilocks.Emulated.reduction_bound

/-- No-wrap product bound for emulated Goldilocks multiplication in `BLS12-381 Fr`:
`(p_G - 1)^2 < r_{BLS12-381}` so `a * b` never wraps modulo `r_{BLS12-381}`. -/
theorem bls12381_emulated_product_bound :
    (Aiur.Library.Field.Goldilocks.Emulated.modulus - 1) ^ 2 <
      Aiur.Library.Field.BLS12381.modulus := by
  decide

/-- No-wrap Euclidean reduction bound for emulated Goldilocks in `BLS12-381 Fr`:
`(2^64 - 1) * p_G + (p_G - 1) < r_{BLS12-381}` so `q * p_G + r` never wraps. -/
theorem bls12381_emulated_reduction_bound :
    (2 ^ 64 - 1) * Aiur.Library.Field.Goldilocks.Emulated.modulus +
      (Aiur.Library.Field.Goldilocks.Emulated.modulus - 1) <
      Aiur.Library.Field.BLS12381.modulus := by
  decide

/-- Generic no-wrap addition/subtraction bound for canonical Goldilocks residues in
any ambient prime modulus `m > 2 * p_G`. -/
theorem goldilocks_emulated_add_bound (m : Nat)
    (hm : 2 * Aiur.Library.Field.Goldilocks.Emulated.modulus < m)
    {a b : Nat}
    (ha : a < Aiur.Library.Field.Goldilocks.Emulated.modulus)
    (hb : b < Aiur.Library.Field.Goldilocks.Emulated.modulus) :
    a + b < m := by
  omega

/-- Emulated Goldilocks addition/subtraction never wraps in `BN254 Fr`. -/
theorem bn254_emulated_add_bound {a b : Nat}
    (ha : a < Aiur.Library.Field.Goldilocks.Emulated.modulus)
    (hb : b < Aiur.Library.Field.Goldilocks.Emulated.modulus) :
    a + b < Aiur.Library.Field.BN254.modulus :=
  goldilocks_emulated_add_bound Aiur.Library.Field.BN254.modulus (by decide) ha hb

/-- Emulated Goldilocks addition/subtraction never wraps in `BLS12-381 Fr`. -/
theorem bls12381_emulated_add_bound {a b : Nat}
    (ha : a < Aiur.Library.Field.Goldilocks.Emulated.modulus)
    (hb : b < Aiur.Library.Field.Goldilocks.Emulated.modulus) :
    a + b < Aiur.Library.Field.BLS12381.modulus :=
  goldilocks_emulated_add_bound Aiur.Library.Field.BLS12381.modulus (by decide) ha hb

/-! ## Section 3: Compression Intrinsic Lowering Pass (`lowerCompressionOps`) -/

/-- Inspect `enums` for the exact nominal enum in `ty` and verify it has the monomorphic
`ByteList` shape: 2 constructors, one nullary (`[]`) and one binary
(`[.field, .ptr (.named enumName [])]`). -/
def findDataByteListDesc (enums : List Aiur.Generic.EnumDecl) (ty : Lower.Ty) :
    Option WitnessIO.DataByteListDesc :=
  match ty with
  | .named nm [] =>
    match enums.find? (·.name == nm) with
    | some ed =>
      if ed.typeParams.isEmpty && ed.constructors.length == 2 then
        match ed.constructors.find? (·.fields.isEmpty),
              ed.constructors.find? (fun c => c.fields == [.field, .ptr (.named nm [])]) with
        | some cNil, some cCons =>
          some { enumName := nm, nilCtor := cNil.name, consCtor := cCons.name }
        | _, _ => none
      else none
    | none => none
  | _ => none

/-- Inspect `enums` for the exact nominal enum in `ty` and verify it has the monomorphic
`DigestWords` shape: 1 constructor with 8 `.field` payloads. -/
def findDigestWordsDesc (enums : List Aiur.Generic.EnumDecl) (ty : Lower.Ty) :
    Option WitnessIO.DigestWordsDesc :=
  match ty with
  | .named nm [] =>
    match enums.find? (·.name == nm) with
    | some ed =>
      if ed.typeParams.isEmpty then
        match ed.constructors with
        | [cMk] =>
          if cMk.fields == List.replicate 8 .field then
            some { enumName := nm, mkCtor := cMk.name }
          else none
        | _ => none
      else none
    | none => none
  | _ => none

/-- Matched `Prog` byte-list enum descriptor, tracking whether the head byte (`headIsObj`)
and/or recursive tail (`tailIsObj`) were widened to `Prog::Obj` by `ShapeInfer`. -/
structure DataByteListSpec where
  desc : WitnessIO.DataByteListDesc
  headIsObj : Bool := false
  tailIsObj : Bool := false
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Inspect `enums` for a `ByteList` nominal enum matching any of the 4 `(head, tail)`
combinations (`Field`/`Obj` head × `&D<id>`/`Obj` tail). -/
def findDataByteListSpec (enums : List Aiur.Generic.EnumDecl) (ty : Lower.Ty) :
    Option DataByteListSpec :=
  match ty with
  | .named nm [] =>
    match enums.find? (·.name == nm) with
    | some ed =>
      if ed.typeParams.isEmpty && ed.constructors.length == 2 then
        match ed.constructors.find? (·.fields.isEmpty) with
        | some cNil =>
          let mkSpec (cCons : Aiur.Generic.ConstructorDecl) (hObj tObj : Bool) : DataByteListSpec :=
            { desc := { enumName := nm, nilCtor := cNil.name, consCtor := cCons.name }
              headIsObj := hObj, tailIsObj := tObj }
          match ed.constructors.find? (fun c => c.fields == [.field, .ptr (.named nm [])]) with
          | some cCons => some (mkSpec cCons false false)
          | none =>
            match ed.constructors.find? (fun c => c.fields == [Lower.objTy, .ptr (.named nm [])]) with
            | some cCons => some (mkSpec cCons true false)
            | none =>
              match ed.constructors.find? (fun c => c.fields == [.field, Lower.objTy]) with
              | some cCons => some (mkSpec cCons false true)
              | none =>
                match ed.constructors.find? (fun c => c.fields == [Lower.objTy, Lower.objTy]) with
                | some cCons => some (mkSpec cCons true true)
                | none => none
        | none => none
      else none
    | none => none
  | _ => none

/-- Inspect `enums` for an 8-word digest struct whose 8 fields are each `Field` (`false`)
or boxed `Obj` (`true`). -/
def findDigestWordsSpec (enums : List Aiur.Generic.EnumDecl) (ty : Lower.Ty) :
    Option (WitnessIO.DigestWordsDesc × List Bool) :=
  match ty with
  | .named nm [] =>
    match enums.find? (·.name == nm) with
    | some ed =>
      if ed.typeParams.isEmpty then
        match ed.constructors with
        | [cMk] =>
          if cMk.fields.length == 8 && cMk.fields.all (fun t => t == .field || t == Lower.objTy) then
            some ({ enumName := nm, mkCtor := cMk.name }, cMk.fields.map (· == Lower.objTy))
          else none
        | _ => none
      else none
    | none => none
  | _ => none

private def dataByteListToStreamNameOf (s : DataByteListSpec) : String :=
  if s.tailIsObj then WitnessIO.tailObjByteListToStreamName s.desc s.headIsObj
  else if s.headIsObj then WitnessIO.objByteListToStreamName s.desc
  else WitnessIO.dataByteListToStreamName s.desc

private def streamToDataByteListNameOf (s : DataByteListSpec) : String :=
  if s.tailIsObj then WitnessIO.streamToTailObjByteListName s.desc s.headIsObj
  else if s.headIsObj then WitnessIO.streamToObjByteListName s.desc
  else WitnessIO.streamToDataByteListName s.desc

private def dataByteListToAddr32NameOf (s : DataByteListSpec) : String :=
  if s.tailIsObj then WitnessIO.tailObjByteListToAddr32Name s.desc s.headIsObj
  else if s.headIsObj then WitnessIO.objByteListToAddr32Name s.desc
  else WitnessIO.dataByteListToAddr32Name s.desc

private def fields32ToDataByteListExprOf (s : DataByteListSpec) (fsVar : String) : Expr :=
  if s.tailIsObj then WitnessIO.fields32ToTailObjByteListExpr s.desc s.headIsObj fsVar
  else if s.headIsObj then WitnessIO.fields32ToObjByteListExpr s.desc fsVar
  else WitnessIO.fields32ToDataByteListExpr s.desc fsVar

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

private def dataByteListToAddr32FnsOf (s : DataByteListSpec) : List Fn :=
  if s.tailIsObj then [WitnessIO.tailObjByteListToAddr32Fn s.desc s.headIsObj]
  else if s.headIsObj then [WitnessIO.objByteListToAddr32Fn s.desc]
  else [WitnessIO.dataByteListToAddr32Fn s.desc]

private def byteListToStreamCall? (enums : List Aiur.Generic.EnumDecl)
    (objByteList? : Option WitnessIO.DataByteListDesc) (bs : String) (bsTy : Lower.Ty) :
    Option Expr :=
  match findDataByteListSpec enums bsTy with
  | some dIn => some (callE (dataByteListToStreamNameOf dIn) [vE bs])
  | none =>
    if bsTy == Lower.objTy then
      objByteList?.map fun dObj => callE (WitnessIO.objSpineToStreamName dObj) [vE bs]
    else none

private def byteListToStreamAdapters (enums : List Aiur.Generic.EnumDecl)
    (objByteList? : Option WitnessIO.DataByteListDesc) (bsTy : Lower.Ty) : List Fn :=
  match findDataByteListSpec enums bsTy with
  | some dIn => dataByteListToStreamFnsOf dIn
  | none =>
    if bsTy == Lower.objTy then
      match objByteList? with
      | some dObj => [WitnessIO.objSpineToStreamFn dObj]
      | none => []
    else []

private def byteListToAddr32Call? (enums : List Aiur.Generic.EnumDecl)
    (objByteList? : Option WitnessIO.DataByteListDesc) (key : String) (keyTy : Lower.Ty) :
    Option Expr :=
  match findDataByteListSpec enums keyTy with
  | some dKey => some (callE (dataByteListToAddr32NameOf dKey) [vE key])
  | none =>
    if keyTy == Lower.objTy then
      objByteList?.map fun dObj => callE (WitnessIO.objSpineToAddr32Name dObj) [vE key]
    else none

private def byteListToAddr32Adapters (enums : List Aiur.Generic.EnumDecl)
    (objByteList? : Option WitnessIO.DataByteListDesc) (keyTy : Lower.Ty) : List Fn :=
  match findDataByteListSpec enums keyTy with
  | some dKey => dataByteListToAddr32FnsOf dKey
  | none =>
    if keyTy == Lower.objTy then
      match objByteList? with
      | some dObj => [WitnessIO.objSpineToAddr32Fn dObj]
      | none => []
    else []

private def streamToByteListCall? (enums : List Aiur.Generic.EnumDecl)
    (objByteList? : Option WitnessIO.DataByteListDesc) (resultTy : Lower.Ty) (raw : Expr) :
    Option Expr :=
  match findDataByteListSpec enums resultTy with
  | some dRes => some (callE (streamToDataByteListNameOf dRes) [raw])
  | none =>
    if resultTy == Lower.objTy then
      objByteList?.map fun dObj => callE (WitnessIO.streamToObjSpineName dObj) [raw]
    else none

private def streamToByteListAdapters (enums : List Aiur.Generic.EnumDecl)
    (objByteList? : Option WitnessIO.DataByteListDesc) (resultTy : Lower.Ty) : List Fn :=
  match findDataByteListSpec enums resultTy with
  | some dRes => streamToDataByteListFnsOf dRes
  | none =>
    if resultTy == Lower.objTy then
      match objByteList? with
      | some dObj => [WitnessIO.streamToObjSpineFn dObj]
      | none => []
    else []

private def fields32ToByteListExpr? (enums : List Aiur.Generic.EnumDecl)
    (objByteList? : Option WitnessIO.DataByteListDesc) (resultTy : Lower.Ty) (fsVar : String) :
    Option Expr :=
  match findDataByteListSpec enums resultTy with
  | some dOut => some (fields32ToDataByteListExprOf dOut fsVar)
  | none =>
    if resultTy == Lower.objTy then
      objByteList?.map fun dObj => WitnessIO.fields32ToObjSpineExpr dObj fsVar
    else none

/-- Infer the exact `ByteList` `DataByteListDesc` (e.g. `D1`) from any bound `ixvm.io.*`
or `blake3.*` function in `fns` whose `ByteList` parameter or result stayed unboxed, so
any sibling intrinsic whose `ByteList` parameter/result widened to `Obj` uses the exact
same constructor names (never confusing `ByteList` with `List`). -/
def inferObjByteListDesc? (enums : List Aiur.Generic.EnumDecl) (fns : List Fn)
    (bound : List (String × CompressionOp)) : Option WitnessIO.DataByteListDesc :=
  bound.findSome? fun (nm, op) =>
    match fns.find? (·.name == nm) with
    | none => none
    | some fnDef =>
      let fromTy (ty : Lower.Ty) : Option WitnessIO.DataByteListDesc :=
        (findDataByteListSpec enums ty).map (·.desc)
      match op with
      | .witness .ixvmReadClaim | .witness .ixvmReadStream => fromTy fnDef.result
      | .witness .ixvmReadChannel =>
        match fromTy fnDef.result with
        | some d => some d
        | none => match fnDef.params with
          | [_, (_, keyTy)] => fromTy keyTy
          | _ => none
      | .witness .ixvmReadTag =>
        match fnDef.params with
        | [_, (_, keyTy)] => fromTy keyTy
        | _ => none
      | .blake3 .hash =>
        match fromTy fnDef.result with
        | some d => some d
        | none => match fnDef.params with
          | [(_, bsTy)] => fromTy bsTy
          | _ => none
      | .blake3 .hashWords =>
        match fnDef.params with
        | [(_, bsTy)] => fromTy bsTy
        | _ => none
      | _ => none

private def unwrapScalarParam (p : String × Lower.Ty) :
    Option (Expr × (Expr → Expr)) :=
  if p.2 == .field then
    some (vE p.1, id)
  else if p.2 == Lower.objTy then
    let raw := "_ixvm_f_" ++ p.1
    some (vE raw, fun body => .letValue (Lower.pN (.bind raw)) (vE p.1) body)
  else none

private def unwrapScalarParams : List (String × Lower.Ty) → Option (List Expr × (Expr → Expr))
  | [] => some ([], id)
  | p :: ps =>
    match unwrapScalarParam p with
    | none => none
    | some (e, wrap1) =>
      match unwrapScalarParams ps with
      | none => none
      | some (es, wrapRest) => some (e :: es, fun body => wrap1 (wrapRest body))

private def wrapScalarResult (resultTy : Lower.Ty) (e : Expr) : Option Expr :=
  if resultTy == .field then some e
  else if resultTy == Lower.objTy then some (Lower.natE e)
  else none

/-- Binding of a lowered `Prog` function `fnName` to a `CompressionOp`.
When `dropFirstParam = true` (used for parametric-modulus `field.*` helpers),
parameter 0 is the ambient prime modulus.
When `canInline = false` (used for `ixvm.io.*` and `ByteList`/`DigestWords`-adapted
`blake3.*` wrappers), call sites retain `.call fnName` and the wrapper stays a shared chip. -/
structure CompressionBinding where
  fnName : String
  op : CompressionOp
  dropFirstParam : Bool := false
  canInline : Bool := true
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Configuration for `lowerCompressionOps` and `lowerCompressionProgram`. -/
structure CompressionConfig where
  /-- Explicit intrinsic bindings resolved from `CircuitSchedule`. -/
  bindings : List CompressionBinding := []
  /-- Lowered `Prog` enum declarations for exact `ByteList`/`DigestWords` adapter synthesis. -/
  enums : List Aiur.Generic.EnumDecl := []
  /-- Enable lowering `field.*` bindings (usually handled by `FieldLower`). -/
  enableField : Bool := false
  /-- Enable lowering `goldilocks.*` bindings to `Goldilocks::*`. -/
  enableGoldilocks : Bool := true
  /-- Enable lowering `blake3.*` bindings to `Blake3::*`. -/
  enableBlake3 : Bool := true
  /-- Enable lowering `stark.io.*` / `kzg.io.*` / `ixvm.io.*` bindings to `WitnessIO`. -/
  enableWitnessIO : Bool := true
  /-- Inline direct call sites whose argument count matches `compressionOpExpr`. -/
  inlineOps : Bool := true
  /-- Optional roots for dead-helper pruning via `InlineFuse.pruneUnreachable`. -/
  pruneRoots : Option (List String) := none
  deriving BEq, Repr, Inhabited

/-- Whether `op` is enabled under `cfg`. -/
def compressionOpEnabled (cfg : CompressionConfig) : CompressionOp → Bool
  | .field _ => cfg.enableField
  | .goldilocks _ => cfg.enableGoldilocks
  | .blake3 _ => cfg.enableBlake3
  | .witness _ => cfg.enableWitnessIO

private def extArrayTy : Lower.Ty := .array .field 3
private def extTupleTy : Lower.Ty := .tuple [.field, .field, .field]

/-- Inline Formal Aiur expression for a `CompressionOp` given operand expressions.
Delegates `.field` to `FieldLower.fieldOpExpr`, and lowers direct `.goldilocks`,
`.blake3`, and `.witness` ops to their corresponding certified library calls. -/
def compressionOpExpr : CompressionOp → List Expr → Option Expr
  | .field fop, xs => fieldOpExpr fop xs
  | .goldilocks gop, xs =>
    if xs.length == gop.arity then
      some (callE gop.qualifiedCall xs)
    else
      match gop, xs with
      | .extAdd, [a0, a1, a2, b0, b1, b2]
      | .extSub, [a0, a1, a2, b0, b1, b2]
      | .extMul, [a0, a1, a2, b0, b1, b2] =>
        some (callE gop.qualifiedCall [.array [a0, a1, a2], .array [b0, b1, b2]])
      | .extInv, [a0, a1, a2] =>
        some (callE gop.qualifiedCall [.array [a0, a1, a2]])
      | _, _ => none
  | .blake3 bop, xs =>
    match bop with
    | .hashWords => none
    | _ => if xs.length == bop.arity then some (callE bop.qualifiedCall xs) else none
  | .witness wop, xs =>
    if wop.isIxvm then none
    else if xs.length == wop.arity then some (callE wop.qualifiedCall xs) else none

/-- Function-body lowering for a `CompressionOp` given typed parameter declarations,
return type, and optional `Prog` enum declarations (for exact `ByteList`/`DigestWords`
adaptation on `ixvm.io.*` and `blake3.{hash,hash_words}`). -/
def compressionOpBody (op : CompressionOp) (params : List (String × Lower.Ty))
    (resultTy : Lower.Ty) (enums : List Aiur.Generic.EnumDecl := [])
    (objByteList? : Option WitnessIO.DataByteListDesc := none) : Option Expr :=
  match op with
  | .field fop =>
    if resultTy == .field && params.all (fun p => p.2 == .field) then
      fieldOpBody fop (params.map Prod.fst)
    else none
  | .goldilocks gop =>
    if !gop.isExt then
      if params.length == gop.arity && resultTy == .field && params.all (fun p => p.2 == .field) then
        some (callE gop.qualifiedCall (params.map fun p => vE p.1))
      else none
    else
      let callArr := fun (args : List Expr) =>
        let raw := callE gop.qualifiedCall args
        if resultTy == extArrayTy then some raw
        else if resultTy == extTupleTy then
          some (letE "_cg_ext" raw
            (.tuple [.index (vE "_cg_ext") 0, .index (vE "_cg_ext") 1, .index (vE "_cg_ext") 2]))
        else none
      match gop.arity, params with
      | 2, [(a, ta), (b, tb)] =>
        if ta == extArrayTy && tb == extArrayTy then
          callArr [vE a, vE b]
        else if ta == extTupleTy && tb == extTupleTy then
          callArr [
            .array [.project (vE a) 0, .project (vE a) 1, .project (vE a) 2],
            .array [.project (vE b) 0, .project (vE b) 1, .project (vE b) 2]]
        else none
      | 1, [(a, ta)] =>
        if ta == extArrayTy then
          callArr [vE a]
        else if ta == extTupleTy then
          callArr [.array [.project (vE a) 0, .project (vE a) 1, .project (vE a) 2]]
        else none
      | 2, [(a0, .field), (a1, .field), (a2, .field), (b0, .field), (b1, .field), (b2, .field)] =>
        callArr [.array [vE a0, vE a1, vE a2], .array [vE b0, vE b1, vE b2]]
      | 1, [(a0, .field), (a1, .field), (a2, .field)] =>
        callArr [.array [vE a0, vE a1, vE a2]]
      | _, _ => none
  | .blake3 bop =>
    match bop, params with
    | .hash, [(bs, bsTy)] =>
      let objBL := objByteList?.orElse fun _ =>
        ((findDataByteListSpec enums resultTy).orElse fun _ => findDataByteListSpec enums bsTy).map (·.desc)
      match byteListToStreamCall? enums objBL bs bsTy,
            fields32ToByteListExpr? enums objBL resultTy "_b3_fs" with
      | some bsStream, some outExpr =>
        some <|
          letE "_b3_fs"
            (callE "Blake3::address_to_fields"
              [callE "Blake3::digest_bytes" [callE "Blake3::hash" [bsStream]]])
            outExpr
      | _, _ =>
        if bsTy == WitnessIO.byteStreamTy && resultTy == WitnessIO.byteStreamTy then
          some (callE "Blake3::hash" [vE bs])
        else none
    | .hashWords, [(bs, bsTy)] =>
      match byteListToStreamCall? enums objByteList? bs bsTy, findDigestWordsSpec enums resultTy with
      | some bsStream, some (dOut, isObjs) =>
        some <|
          letE "_b3_ws"
            (callE "Blake3::pack_digest" [callE "Blake3::hash" [bsStream]])
            (WitnessIO.fields8ToDigestWordsMixedExpr dOut isObjs "_b3_ws")
      | _, _ =>
        if bsTy == WitnessIO.byteStreamTy && resultTy == .array .field 8 then
          some (callE "Blake3::pack_digest" [callE "Blake3::hash" [vE bs]])
        else none
    | .hash, _ | .hashWords, _ => none
    | _, _ =>
      if params.length == bop.arity then
        some (callE bop.qualifiedCall (params.map fun p => vE p.1))
      else none
  | .witness wop =>
    match wop with
    | .ixvmReadClaim =>
      if params.length == 8 then
        match unwrapScalarParams params with
        | some (argEs, wrap) =>
          let raw := callE "IxVMIO::read_claim" argEs
          if resultTy == WitnessIO.byteStreamTy then some (wrap raw)
          else (streamToByteListCall? enums objByteList? resultTy raw).map wrap
        | none => none
      else none
    | .ixvmReadChannel =>
      match params with
      | [(ch, chTy), (key, keyTy)] =>
        match unwrapScalarParam (ch, chTy) with
        | some (chE, wrap) =>
          if keyTy == .array .field 32 && resultTy == WitnessIO.byteStreamTy then
            some (wrap (callE "IxVMIO::read_info" [chE, vE key]))
          else
            let objBL := objByteList?.orElse fun _ =>
              ((findDataByteListSpec enums resultTy).orElse fun _ => findDataByteListSpec enums keyTy).map (·.desc)
            match byteListToAddr32Call? enums objBL key keyTy with
            | some keyAddr32 =>
              (streamToByteListCall? enums objBL resultTy
                (callE "IxVMIO::read_info" [chE, keyAddr32])).map wrap
            | none => none
        | none => none
      | _ => none
    | .ixvmReadTag =>
      match params with
      | [(ch, chTy), (key, keyTy)] =>
        match unwrapScalarParam (ch, chTy) with
        | some (chE, wrap) =>
          if keyTy == .array .field 32 then
            (wrapScalarResult resultTy (callE "IxVMIO::read_tag" [chE, vE key])).map wrap
          else match byteListToAddr32Call? enums objByteList? key keyTy with
            | some keyAddr32 =>
              (wrapScalarResult resultTy (callE "IxVMIO::read_tag" [chE, keyAddr32])).map wrap
            | none => none
        | none => none
      | _ => none
    | .ixvmReadStream =>
      match params with
      | [pCh, pIdx, pLen] =>
        match unwrapScalarParams [pCh, pIdx, pLen] with
        | some (argEs, wrap) =>
          let raw := callE "IxVMIO::read_stream" argEs
          if resultTy == WitnessIO.byteStreamTy then some (wrap raw)
          else (streamToByteListCall? enums objByteList? resultTy raw).map wrap
        | none => none
      | _ => none
    | .starkReadChannel | .starkReadByteStream | .kzgReadChannel | .kzgSizedChannel =>
      if params.length == wop.arity then
        some (callE wop.qualifiedCall (params.map fun p => vE p.1))
      else none

/-- Local call-site rewriter for bound compression intrinsics.
Only inlines non-ext ops with `canInline = true` directly at call sites;
ext wrappers and `ByteList`/`DigestWords`-adapted `ixvm.io.*`/`blake3.*` wrappers
keep their body rewritten while call sites remain `.call nm`. -/
def lowerCompressionCall (bindings : List CompressionBinding) (inlineOps : Bool)
    (nm : String) (targs : Option (List Lower.Ty)) (xs xs' : List Expr) : Expr :=
  if inlineOps && targs == some [] then
    match bindings.find? (·.fnName == nm) with
    | some b =>
      if !b.canInline then .call nm targs xs'
      else
        match b.op with
        | .goldilocks gop =>
          if gop.isExt then .call nm targs xs'
          else (compressionOpExpr b.op xs').getD (.call nm targs xs')
        | .field _ =>
          if !b.dropFirstParam then
            (compressionOpExpr b.op xs').getD (.call nm targs xs')
          else
            match xs, xs' with
            | .literal _ :: _, _ :: rest' =>
              (compressionOpExpr b.op rest').getD (.call nm targs xs')
            | _, _ => .call nm targs xs'
        | _ => (compressionOpExpr b.op xs').getD (.call nm targs xs')
    | none => .call nm targs xs'
  else .call nm targs xs'

mutual

/-- Strictly structural bottom-up compression-intrinsic expression rewriter. -/
def lowerCompressionExpr (bindings : List CompressionBinding) (inlineOps : Bool) : Expr → Expr
  | .call nm targs xs =>
    let xs' := lowerCompressionExprList bindings inlineOps xs
    lowerCompressionCall bindings inlineOps nm targs xs xs'
  | .tuple xs => .tuple (lowerCompressionExprList bindings inlineOps xs)
  | .array xs => .array (lowerCompressionExprList bindings inlineOps xs)
  | .construct ty targs nm xs =>
    .construct ty targs nm (lowerCompressionExprList bindings inlineOps xs)
  | .constructAs ty targs nm xs =>
    .constructAs ty targs nm (lowerCompressionExprList bindings inlineOps xs)
  | .record ty fs => .record ty (lowerCompressionExprList bindings inlineOps fs)
  | .update ty fs => .update ty (lowerCompressionExprList bindings inlineOps fs)
  | .builtin op xs => .builtin op (lowerCompressionExprList bindings inlineOps xs)
  | .repeat x n => .repeat (lowerCompressionExpr bindings inlineOps x) n
  | .index x i => .index (lowerCompressionExpr bindings inlineOps x) i
  | .slice x a b => .slice (lowerCompressionExpr bindings inlineOps x) a b
  | .member x f => .member (lowerCompressionExpr bindings inlineOps x) f
  | .project x i => .project (lowerCompressionExpr bindings inlineOps x) i
  | .store x => .store (lowerCompressionExpr bindings inlineOps x)
  | .load x => .load (lowerCompressionExpr bindings inlineOps x)
  | .hint ty x ch => .hint ty (lowerCompressionExpr bindings inlineOps x) ch
  | .neg x => .neg (lowerCompressionExpr bindings inlineOps x)
  | .binary op x y =>
    .binary op (lowerCompressionExpr bindings inlineOps x)
      (lowerCompressionExpr bindings inlineOps y)
  | .letValue p x b =>
    .letValue p (lowerCompressionExpr bindings inlineOps x)
      (lowerCompressionExpr bindings inlineOps b)
  | .matchValue s arms =>
    .matchValue (lowerCompressionExpr bindings inlineOps s)
      (lowerCompressionArms bindings inlineOps arms)
  | .literal n => .literal n
  | .var x => .var x
  | .global nm targs => .global nm targs
  | .control c e => .control c e

def lowerCompressionExprList (bindings : List CompressionBinding) (inlineOps : Bool) :
    List Expr → List Expr
  | [] => []
  | x :: xs =>
    lowerCompressionExpr bindings inlineOps x :: lowerCompressionExprList bindings inlineOps xs

def lowerCompressionArms (bindings : List CompressionBinding) (inlineOps : Bool) :
    List (Pat × Expr) → List (Pat × Expr)
  | [] => []
  | (p, b) :: rest =>
    (p, lowerCompressionExpr bindings inlineOps b) :: lowerCompressionArms bindings inlineOps rest

end

/-- Lower a single `Lower.Fn`: if `f` is bound to an enabled `CompressionOp` with a
matching typed signature, replace its body with the library intrinsic call (marking
`isInline := b.canInline`); otherwise rewrite its body via `lowerCompressionExpr`. -/
def lowerCompressionFn (bindings : List CompressionBinding) (inlineOps : Bool) (f : Fn)
    (enums : List Aiur.Generic.EnumDecl := [])
    (objByteList? : Option WitnessIO.DataByteListDesc := none) : Fn :=
  match bindings.find? (·.fnName == f.name) with
  | some b =>
    if f.typeParams.isEmpty then
      let opParams := if b.dropFirstParam then f.params.drop 1 else f.params
      match compressionOpBody b.op opParams f.result enums objByteList? with
      | some body' => { f with body := body', isInline := b.canInline }
      | none => { f with body := lowerCompressionExpr bindings inlineOps f.body }
    else
      { f with body := lowerCompressionExpr bindings inlineOps f.body }
  | none =>
    { f with body := lowerCompressionExpr bindings inlineOps f.body }

/-- Adapter helper functions demanded by a single lowered binding `(b, f)` against `enums`. -/
def adaptersForFn (enums : List Aiur.Generic.EnumDecl) (b : CompressionBinding) (f : Fn)
    (objByteList? : Option WitnessIO.DataByteListDesc := none) : List Fn :=
  if !f.typeParams.isEmpty then []
  else
    let opParams := if b.dropFirstParam then f.params.drop 1 else f.params
    match b.op with
    | .blake3 .hash =>
      match opParams with
      | [(_, bsTy)] =>
        let objBL := objByteList?.orElse fun _ =>
          ((findDataByteListSpec enums f.result).orElse fun _ => findDataByteListSpec enums bsTy).map (·.desc)
        if (fields32ToByteListExpr? enums objBL f.result "_b3_fs").isSome then
          byteListToStreamAdapters enums objBL bsTy
        else []
      | _ => []
    | .blake3 .hashWords =>
      match opParams with
      | [(_, bsTy)] =>
        if (findDigestWordsSpec enums f.result).isSome then
          byteListToStreamAdapters enums objByteList? bsTy
        else []
      | _ => []
    | .witness .ixvmReadClaim =>
      if opParams.length == 8 && (unwrapScalarParams opParams).isSome then
        streamToByteListAdapters enums objByteList? f.result
      else []
    | .witness .ixvmReadChannel =>
      match opParams with
      | [pCh, (_, keyTy)] =>
        if (unwrapScalarParam pCh).isSome then
          let objBL := objByteList?.orElse fun _ =>
            ((findDataByteListSpec enums f.result).orElse fun _ => findDataByteListSpec enums keyTy).map (·.desc)
          let kFns := byteListToAddr32Adapters enums objBL keyTy
          let rFns := streamToByteListAdapters enums objBL f.result
          if !kFns.isEmpty && !rFns.isEmpty then kFns ++ rFns else []
        else []
      | _ => []
    | .witness .ixvmReadTag =>
      match opParams with
      | [pCh, (_, keyTy)] =>
        if (unwrapScalarParam pCh).isSome && (f.result == .field || f.result == Lower.objTy) then
          byteListToAddr32Adapters enums objByteList? keyTy
        else []
      | _ => []
    | .witness .ixvmReadStream =>
      match opParams with
      | [pCh, pIdx, pLen] =>
        if (unwrapScalarParams [pCh, pIdx, pLen]).isSome then
          streamToByteListAdapters enums objByteList? f.result
        else []
      | _ => []
    | _ => []

private def dedupFnsByName (seen : List String) : List Fn → List Fn
  | [] => []
  | f :: rest =>
    if seen.contains f.name then dedupFnsByName seen rest
    else f :: dedupFnsByName (f.name :: seen) rest

/-- Deduplicated `Prog` adapter helper functions demanded by `active` bindings over `fns`. -/
def demandedAdapterFns (enums : List Aiur.Generic.EnumDecl)
    (active : List CompressionBinding) (fns : List Fn)
    (objByteList? : Option WitnessIO.DataByteListDesc := none) : List Fn :=
  let raw := fns.flatMap fun f =>
    match active.find? (·.fnName == f.name) with
    | some b => adaptersForFn enums b f objByteList?
    | none => []
  dedupFnsByName (fns.map (·.name)) raw

/-- Core compression-intrinsic lowering pass on a list of `Lower.Fn`s (before pruning). -/
def lowerCompressionOpsCore (cfg : CompressionConfig) (fns : List Fn) : List Fn :=
  let active := cfg.bindings.filter (fun b => compressionOpEnabled cfg b.op)
  if active.isEmpty then fns
  else
    let objBL := inferObjByteListDesc? cfg.enums fns (active.map fun b => (b.fnName, b.op))
    let adapters := demandedAdapterFns cfg.enums active fns objBL
    fns.map (fun f => lowerCompressionFn active cfg.inlineOps f cfg.enums objBL) ++ adapters

/-- Full compression-intrinsic lowering pass (with optional `pruneUnreachable`). -/
def lowerCompressionOps (cfg : CompressionConfig) (fns : List Fn) : List Fn :=
  let lowered := lowerCompressionOpsCore cfg fns
  match cfg.pruneRoots with
  | some roots => pruneUnreachable roots lowered
  | none => lowered

/-- Apply `lowerCompressionOps` to a `TypedLower.LoweredProgram` and recompute its
minimal `TableTier`. -/
def lowerCompressionProgram (cfg : CompressionConfig) (lp : LoweredProgram) : LoweredProgram :=
  let cfg' := if cfg.enums.isEmpty then { cfg with enums := lp.program.enums } else cfg
  let fns' := lowerCompressionOps cfg' lp.program.functions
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

/-- Resolve all `@[circuit_intrinsic "..."]` directives from a resolved
`Schedule.CircuitSchedule` (`byFun` / `byAddress`) into concrete `CompressionBinding`s
against the lowered `Prog` functions `fns` and enum declarations `enums`. -/
def resolveCompressionBindings (src : IxCC.Src.Program) (P : IxCC.Fir.Program)
    (resolvedSched : Schedule.CircuitSchedule) (fns : List Fn)
    (enums : List Aiur.Generic.EnumDecl := []) : List CompressionBinding :=
  let candidatePairs : List (String × CompressionOp) :=
    P.funList.filterMap fun (fid, fd) => do
      let fs := resolvedSched.forFun fid (funAddress? src fd)
      let intrName ← fs.intrinsic
      let op ← CompressionOp.ofIntrinsicName? intrName
      return (funName fid, op)
  let objBL := inferObjByteListDesc? enums fns candidatePairs
  P.funList.filterMap fun (fid, fd) => do
    let fs := resolvedSched.forFun fid (funAddress? src fd)
    let intrName ← fs.intrinsic
    let op ← CompressionOp.ofIntrinsicName? intrName
    let nm := funName fid
    let fnDef ← fns.find? (·.name == nm)
    if !fnDef.typeParams.isEmpty then none
    else
      match op with
      | .field fop =>
        if !allFieldParams fnDef then none
        else if fnDef.params.length == fop.arity then
          some { fnName := nm, op, dropFirstParam := false, canInline := true }
        else if fnDef.params.length == fop.arity + 1 then
          some { fnName := nm, op, dropFirstParam := true, canInline := true }
        else none
      | _ =>
        if (compressionOpBody op fnDef.params fnDef.result enums objBL).isSome then
          let canInl := match op with
            | .blake3 .hashWords => false
            | .blake3 .hash =>
              match fnDef.params with
              | [(_, bsTy)] =>
                bsTy == WitnessIO.byteStreamTy && fnDef.result == WitnessIO.byteStreamTy
              | _ => false
            | .witness wop => !wop.isIxvm
            | _ => true
          some { fnName := nm, op, dropFirstParam := false, canInline := canInl }
        else none

/-- Fail-closed validation: verify that every reachable function in `P` carrying an enabled
non-field `@[circuit_intrinsic "..."]` directive (`blake3.*`, `ixvm.io.*`, `goldilocks.*`,
`stark.io.*`, `kzg.io.*`) successfully matched `compressionOpBody`, refusing to silently
emit unlowered Lean stub bodies. -/
def validateCompressionBindings (src : IxCC.Src.Program) (P : IxCC.Fir.Program)
    (resolvedSched : Schedule.CircuitSchedule) (fns : List Fn)
    (enums : List Aiur.Generic.EnumDecl)
    (enableGoldilocks enableBlake3 enableWitnessIO : Bool) : Except String Unit := do
  let candidatePairs : List (String × CompressionOp) :=
    P.funList.filterMap fun (fid, fd) => do
      let fs := resolvedSched.forFun fid (funAddress? src fd)
      let intrName ← fs.intrinsic
      let op ← CompressionOp.ofIntrinsicName? intrName
      return (funName fid, op)
  let objBL := inferObjByteListDesc? enums fns candidatePairs
  for (fid, fd) in P.funList do
    let fs := resolvedSched.forFun fid (funAddress? src fd)
    if let some intrName := fs.intrinsic then
      if let some op := CompressionOp.ofIntrinsicName? intrName then
        let enabled := match op with
          | .field _ => false
          | .goldilocks _ => enableGoldilocks
          | .blake3 _ => enableBlake3
          | .witness _ => enableWitnessIO
        if enabled then
          let nm := funName fid
          match fns.find? (·.name == nm) with
          | none =>
            throw s!"compression intrinsic '{intrName}' on {nm}: lowered function missing"
          | some fnDef =>
            if !fnDef.typeParams.isEmpty ||
                (compressionOpBody op fnDef.params fnDef.result enums objBL).isNone then
              throw s!"compression intrinsic '{intrName}' on {nm} failed signature match: \
                params={reprStr fnDef.params}, result={reprStr fnDef.result}"

/-! ## Section 4: Plainness Preservation Theorems (`Lower.isPlainExpr = true`, Zero `sorry`) -/

private theorem isPlainList_vars (ns : List String) :
    isPlainList (ns.map vE) = true := by
  induction ns with
  | nil => rfl
  | cons _ rest ih => simp only [List.map, isPlainList, Bool.and_eq_true]; exact ⟨rfl, ih⟩

private theorem isPlainList_paramVars (ps : List (String × Lower.Ty)) :
    isPlainList (ps.map fun p => vE p.1) = true := by
  induction ps with
  | nil => rfl
  | cons _ rest ih => simp only [List.map, isPlainList, Bool.and_eq_true]; exact ⟨rfl, ih⟩

/-- Every expression produced by `compressionOpExpr` is plain (`isPlainExpr = true`)
whenever its operand expressions are plain. -/
theorem compressionOp_plain {op : CompressionOp} {xs : List Expr} {e : Expr}
    (h : compressionOpExpr op xs = some e) (hxs : isPlainList xs = true) :
    isPlainExpr e = true := by
  cases op with
  | field fop =>
    exact isPlainExpr_fieldOpExpr h hxs
  | goldilocks gop =>
    simp only [compressionOpExpr] at h
    split at h
    · injection h with h; subst h
      simp [callE, isPlainExpr, hxs]
    · cases gop <;>
        rcases xs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | _⟩⟩⟩⟩⟩⟩ <;>
        simp only [Option.some.injEq, reduceCtorEq] at h
      all_goals subst h
      all_goals simp only [isPlainList, Bool.and_true, Bool.and_eq_true] at hxs
      all_goals simp [callE, isPlainExpr, isPlainList, hxs]
  | blake3 bop =>
    cases bop <;> simp only [compressionOpExpr] at h
    · split at h
      · injection h with h; subst h; simp [callE, isPlainExpr, hxs]
      · cases h
    · split at h
      · injection h with h; subst h; simp [callE, isPlainExpr, hxs]
      · cases h
    · cases h
    · split at h
      · injection h with h; subst h; simp [callE, isPlainExpr, hxs]
      · cases h
  | witness wop =>
    simp only [compressionOpExpr] at h
    split at h
    · cases h
    · split at h
      · injection h with h; subst h
        simp [callE, isPlainExpr, hxs]
      · cases h

private theorem isPlainExpr_fields32ToDataByteListExprOf
    (s : DataByteListSpec) (fsVar : String) :
    isPlainExpr (fields32ToDataByteListExprOf s fsVar) = true := by
  rcases s with ⟨d, hObj, tObj⟩
  cases tObj with
  | true =>
    simp [fields32ToDataByteListExprOf, WitnessIO.isPlainExpr_fields32ToTailObjByteListExpr]
  | false =>
    cases hObj with
    | true =>
      simp [fields32ToDataByteListExprOf, WitnessIO.isPlainExpr_fields32ToObjByteListExpr]
    | false =>
      simp [fields32ToDataByteListExprOf, WitnessIO.isPlainExpr_fields32ToDataByteListExpr]

private theorem dataByteListToStreamFnsOf_plain (s : DataByteListSpec) :
    ∀ g ∈ dataByteListToStreamFnsOf s, isPlainExpr g.body = true := by
  rcases s with ⟨d, hObj, tObj⟩
  intro g hg
  cases tObj with
  | true =>
    simp only [dataByteListToStreamFnsOf, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact WitnessIO.isPlainExpr_objSpineToStreamBody d
    · exact WitnessIO.isPlainExpr_tailObjByteListToStreamBody d hObj
  | false =>
    cases hObj with
    | true =>
      simp only [dataByteListToStreamFnsOf, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
        List.not_mem_nil, or_false] at hg
      subst hg
      exact WitnessIO.isPlainExpr_objByteListToStreamBody d
    | false =>
      simp only [dataByteListToStreamFnsOf, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
        List.not_mem_nil, or_false] at hg
      subst hg
      exact WitnessIO.isPlainExpr_dataByteListToStreamBody d

private theorem streamToDataByteListFnsOf_plain (s : DataByteListSpec) :
    ∀ g ∈ streamToDataByteListFnsOf s, isPlainExpr g.body = true := by
  rcases s with ⟨d, hObj, tObj⟩
  intro g hg
  cases tObj with
  | true =>
    simp only [streamToDataByteListFnsOf, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact WitnessIO.isPlainExpr_streamToObjSpineBody d
    · exact WitnessIO.isPlainExpr_streamToTailObjByteListBody d hObj
  | false =>
    cases hObj with
    | true =>
      simp only [streamToDataByteListFnsOf, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
        List.not_mem_nil, or_false] at hg
      subst hg
      exact WitnessIO.isPlainExpr_streamToObjByteListBody d
    | false =>
      simp only [streamToDataByteListFnsOf, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
        List.not_mem_nil, or_false] at hg
      subst hg
      exact WitnessIO.isPlainExpr_streamToDataByteListBody d

private theorem dataByteListToAddr32FnsOf_plain (s : DataByteListSpec) :
    ∀ g ∈ dataByteListToAddr32FnsOf s, isPlainExpr g.body = true := by
  rcases s with ⟨d, hObj, tObj⟩
  intro g hg
  cases tObj with
  | true =>
    simp only [dataByteListToAddr32FnsOf, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hg
    subst hg
    exact WitnessIO.isPlainExpr_tailObjByteListToAddr32Body d hObj
  | false =>
    cases hObj with
    | true =>
      simp only [dataByteListToAddr32FnsOf, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
        List.not_mem_nil, or_false] at hg
      subst hg
      exact WitnessIO.isPlainExpr_objByteListToAddr32Body d
    | false =>
      simp only [dataByteListToAddr32FnsOf, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
        List.not_mem_nil, or_false] at hg
      subst hg
      exact WitnessIO.isPlainExpr_dataByteListToAddr32Body d

private theorem byteListToStreamCall?_plain {enums : List Aiur.Generic.EnumDecl}
    {objBL : Option WitnessIO.DataByteListDesc} {bs : String} {bsTy : Lower.Ty} {e : Expr}
    (h : byteListToStreamCall? enums objBL bs bsTy = some e) :
    isPlainExpr e = true := by
  unfold byteListToStreamCall? at h
  split at h
  · injection h with h; subst h; rfl
  · split at h
    · cases objBL with
      | none => cases h
      | some dObj => simp only [Option.map_some, Option.some.injEq] at h; subst h; rfl
    · cases h

private theorem byteListToAddr32Call?_plain {enums : List Aiur.Generic.EnumDecl}
    {objBL : Option WitnessIO.DataByteListDesc} {key : String} {keyTy : Lower.Ty} {e : Expr}
    (h : byteListToAddr32Call? enums objBL key keyTy = some e) :
    isPlainExpr e = true := by
  unfold byteListToAddr32Call? at h
  split at h
  · injection h with h; subst h; rfl
  · split at h
    · cases objBL with
      | none => cases h
      | some dObj => simp only [Option.map_some, Option.some.injEq] at h; subst h; rfl
    · cases h

private theorem streamToByteListCall?_plain {enums : List Aiur.Generic.EnumDecl}
    {objBL : Option WitnessIO.DataByteListDesc} {resultTy : Lower.Ty} {raw e : Expr}
    (hraw : isPlainExpr raw = true)
    (h : streamToByteListCall? enums objBL resultTy raw = some e) :
    isPlainExpr e = true := by
  unfold streamToByteListCall? at h
  split at h
  · injection h with h; subst h; simp [callE, isPlainExpr, isPlainList, hraw]
  · split at h
    · cases objBL with
      | none => cases h
      | some dObj =>
        simp only [Option.map_some, Option.some.injEq] at h; subst h
        simp [callE, isPlainExpr, isPlainList, hraw]
    · cases h

private theorem fields32ToByteListExpr?_plain {enums : List Aiur.Generic.EnumDecl}
    {objBL : Option WitnessIO.DataByteListDesc} {resultTy : Lower.Ty} {fsVar : String} {e : Expr}
    (h : fields32ToByteListExpr? enums objBL resultTy fsVar = some e) :
    isPlainExpr e = true := by
  unfold fields32ToByteListExpr? at h
  split at h
  · injection h with h; subst h; exact isPlainExpr_fields32ToDataByteListExprOf _ _
  · split at h
    · cases objBL with
      | none => cases h
      | some dObj =>
        simp only [Option.map_some, Option.some.injEq] at h; subst h
        exact WitnessIO.isPlainExpr_fields32ToObjSpineExpr dObj fsVar
    · cases h

private theorem byteListToStreamAdapters_plain (enums : List Aiur.Generic.EnumDecl)
    (objBL : Option WitnessIO.DataByteListDesc) (bsTy : Lower.Ty) :
    ∀ g ∈ byteListToStreamAdapters enums objBL bsTy, isPlainExpr g.body = true := by
  intro g hg
  unfold byteListToStreamAdapters at hg
  split at hg
  · exact dataByteListToStreamFnsOf_plain _ g hg
  · split at hg
    · cases objBL with
      | none => cases hg
      | some dObj =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg; subst hg
        exact WitnessIO.isPlainExpr_objSpineToStreamBody dObj
    · cases hg

private theorem byteListToAddr32Adapters_plain (enums : List Aiur.Generic.EnumDecl)
    (objBL : Option WitnessIO.DataByteListDesc) (keyTy : Lower.Ty) :
    ∀ g ∈ byteListToAddr32Adapters enums objBL keyTy, isPlainExpr g.body = true := by
  intro g hg
  unfold byteListToAddr32Adapters at hg
  split at hg
  · exact dataByteListToAddr32FnsOf_plain _ g hg
  · split at hg
    · cases objBL with
      | none => cases hg
      | some dObj =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg; subst hg
        exact WitnessIO.isPlainExpr_objSpineToAddr32Body dObj
    · cases hg

private theorem streamToByteListAdapters_plain (enums : List Aiur.Generic.EnumDecl)
    (objBL : Option WitnessIO.DataByteListDesc) (resultTy : Lower.Ty) :
    ∀ g ∈ streamToByteListAdapters enums objBL resultTy, isPlainExpr g.body = true := by
  intro g hg
  unfold streamToByteListAdapters at hg
  split at hg
  · exact streamToDataByteListFnsOf_plain _ g hg
  · split at hg
    · cases objBL with
      | none => cases hg
      | some dObj =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg; subst hg
        exact WitnessIO.isPlainExpr_streamToObjSpineBody dObj
    · cases hg

private theorem unwrapScalarParam_plain {p : String × Lower.Ty} {e : Expr} {w : Expr → Expr}
    (h : unwrapScalarParam p = some (e, w)) :
    isPlainExpr e = true ∧ ∀ body, isPlainExpr body = true → isPlainExpr (w body) = true := by
  unfold unwrapScalarParam at h
  split at h
  · injection h with h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨rfl, fun _ hb => hb⟩
  · split at h
    · injection h with h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨rfl, fun body hb => by simp [isPlainExpr, vE, hb]⟩
    · cases h

private theorem unwrapScalarParams_plain :
    ∀ {ps : List (String × Lower.Ty)} {es : List Expr} {w : Expr → Expr},
      unwrapScalarParams ps = some (es, w) →
      isPlainList es = true ∧ ∀ body, isPlainExpr body = true → isPlainExpr (w body) = true
  | [], _, _, h => by
    simp only [unwrapScalarParams, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, fun _ hb => hb⟩
  | p :: ps, _, _, h => by
    unfold unwrapScalarParams at h
    cases h1 : unwrapScalarParam p with
    | none => rw [h1] at h; cases h
    | some ew1 =>
      rcases ew1 with ⟨e1, w1⟩
      rw [h1] at h
      cases h2 : unwrapScalarParams ps with
      | none => rw [h2] at h; cases h
      | some ew2 =>
        rcases ew2 with ⟨es2, w2⟩
        rw [h2] at h
        injection h with h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        obtain ⟨he1, hw1⟩ := unwrapScalarParam_plain h1
        obtain ⟨hes2, hw2⟩ := unwrapScalarParams_plain h2
        exact ⟨by simp [isPlainList, he1, hes2], fun body hb => hw1 _ (hw2 _ hb)⟩

private theorem wrapScalarResult_plain {resultTy : Lower.Ty} {e out : Expr}
    (h : wrapScalarResult resultTy e = some out) (he : isPlainExpr e = true) :
    isPlainExpr out = true := by
  unfold wrapScalarResult at h
  split at h
  · injection h with h; subst h; exact he
  · split at h
    · injection h with h; subst h; simp [Lower.natE, Lower.mk, isPlainExpr, isPlainList, he]
    · cases h

private theorem isPlainExpr_extCallWrap (qname : String) (resultTy : Lower.Ty)
    {args : List Expr} (hargs : isPlainList args = true) {e : Expr}
    (h : (if resultTy == extArrayTy then some (callE qname args)
          else if resultTy == extTupleTy then
            some (letE "_cg_ext" (callE qname args)
              (.tuple [.index (vE "_cg_ext") 0, .index (vE "_cg_ext") 1, .index (vE "_cg_ext") 2]))
          else none) = some e) :
    isPlainExpr e = true := by
  split at h
  · injection h with h; subst h
    simp [callE, isPlainExpr, hargs]
  · split at h
    · injection h with h; subst h
      simp [letE, callE, vE, isPlainExpr, isPlainList, hargs]
    · cases h

/-- Every function body produced by `compressionOpBody` is plain (`isPlainExpr = true`). -/
theorem compressionOpBody_plain {op : CompressionOp} {params : List (String × Lower.Ty)}
    {resultTy : Lower.Ty} {enums : List Aiur.Generic.EnumDecl}
    {objByteList? : Option WitnessIO.DataByteListDesc} {e : Expr}
    (h : compressionOpBody op params resultTy enums objByteList? = some e) :
    isPlainExpr e = true := by
  cases op with
  | field fop =>
    simp only [compressionOpBody] at h
    split at h
    · exact isPlainExpr_fieldOpBody h
    · cases h
  | goldilocks gop =>
    simp only [compressionOpBody] at h
    split at h
    · split at h
      · injection h with h; subst h
        simp [callE, isPlainExpr, isPlainList_paramVars]
      · cases h
    · split at h
      · split at h
        · exact isPlainExpr_extCallWrap _ _ (by simp [isPlainList, vE, isPlainExpr]) h
        · split at h
          · exact isPlainExpr_extCallWrap _ _ (by simp [isPlainList, vE, isPlainExpr]) h
          · cases h
      · split at h
        · exact isPlainExpr_extCallWrap _ _ (by simp [isPlainList, vE, isPlainExpr]) h
        · split at h
          · exact isPlainExpr_extCallWrap _ _ (by simp [isPlainList, vE, isPlainExpr]) h
          · cases h
      · exact isPlainExpr_extCallWrap _ _ (by simp [isPlainList, vE, isPlainExpr]) h
      · exact isPlainExpr_extCallWrap _ _ (by simp [isPlainList, vE, isPlainExpr]) h
      · cases h
  | blake3 bop =>
    cases bop with
    | hash =>
      simp only [compressionOpBody] at h
      cases params with
      | cons p1 rest1 =>
        cases rest1 with
        | nil =>
          dsimp only at h
          cases hs : byteListToStreamCall? enums
              (objByteList?.orElse fun _ =>
                ((findDataByteListSpec enums resultTy).orElse fun _ =>
                  findDataByteListSpec enums p1.2).map (·.desc)) p1.1 p1.2 with
          | some bsStream =>
            cases ho : fields32ToByteListExpr? enums
                (objByteList?.orElse fun _ =>
                  ((findDataByteListSpec enums resultTy).orElse fun _ =>
                    findDataByteListSpec enums p1.2).map (·.desc)) resultTy "_b3_fs" with
            | some outExpr =>
              simp only [hs, ho, Option.some.injEq] at h; subst h
              simp [letE, callE, isPlainExpr, isPlainList,
                byteListToStreamCall?_plain hs, fields32ToByteListExpr?_plain ho]
            | none =>
              simp only [hs, ho] at h
              split at h
              · injection h with h; subst h; rfl
              · cases h
          | none =>
            simp only [hs] at h
            split at h
            · injection h with h; subst h; rfl
            · cases h
        | cons _ _ => cases h
      | nil => cases h
    | hashWords =>
      simp only [compressionOpBody] at h
      cases params with
      | cons p1 rest1 =>
        cases rest1 with
        | nil =>
          dsimp only at h
          cases hs : byteListToStreamCall? enums objByteList? p1.1 p1.2 with
          | some bsStream =>
            cases ho : findDigestWordsSpec enums resultTy with
            | some dw =>
              rcases dw with ⟨dOut, isObjs⟩
              simp only [hs, ho, Option.some.injEq] at h; subst h
              simp [letE, callE, isPlainExpr, isPlainList,
                byteListToStreamCall?_plain hs, WitnessIO.isPlainExpr_fields8ToDigestWordsMixedExpr]
            | none =>
              simp only [hs, ho] at h
              split at h
              · injection h with h; subst h; rfl
              · cases h
          | none =>
            simp only [hs] at h
            split at h
            · injection h with h; subst h; rfl
            · cases h
        | cons _ _ => cases h
      | nil => cases h
    | compressInit | packDigest =>
      simp only [compressionOpBody] at h
      split at h
      · injection h with h; subst h
        simp [callE, isPlainExpr, isPlainList_paramVars]
      · cases h
  | witness wop =>
    cases wop with
    | ixvmReadClaim =>
      simp only [compressionOpBody] at h
      split at h
      · cases hu : unwrapScalarParams params with
        | none => simp [hu] at h
        | some ew =>
          rcases ew with ⟨argEs, wrap⟩
          simp only [hu] at h
          obtain ⟨hargs, hwrap⟩ := unwrapScalarParams_plain hu
          split at h
          · injection h with h; subst h
            exact hwrap _ (by simp [callE, isPlainExpr, hargs])
          · cases hs : streamToByteListCall? enums objByteList? resultTy (callE "IxVMIO::read_claim" argEs) with
            | none => simp [hs] at h
            | some body' =>
              simp only [hs, Option.map_some, Option.some.injEq] at h; subst h
              exact hwrap _ (streamToByteListCall?_plain (by simp [callE, isPlainExpr, hargs]) hs)
      · cases h
    | ixvmReadChannel =>
      simp only [compressionOpBody] at h
      cases params with
      | nil => cases h
      | cons p1 rest1 =>
        cases rest1 with
        | nil => cases h
        | cons p2 rest2 =>
          cases rest2 with
          | cons _ _ => cases h
          | nil =>
            dsimp only at h
            cases hu : unwrapScalarParam p1 with
            | none => simp [hu] at h
            | some ew =>
              rcases ew with ⟨chE, wrap⟩
              simp only [hu] at h
              obtain ⟨hch, hwrap⟩ := unwrapScalarParam_plain hu
              split at h
              · injection h with h; subst h
                exact hwrap _ (by simp [callE, isPlainExpr, isPlainList, hch, vE])
              · set objBL := objByteList?.orElse fun _ =>
                  ((findDataByteListSpec enums resultTy).orElse fun _ =>
                    findDataByteListSpec enums p2.2).map (·.desc)
                cases hk : byteListToAddr32Call? enums objBL p2.1 p2.2 with
                | none => simp [hk] at h
                | some keyAddr32 =>
                  simp only [hk] at h
                  cases hs : streamToByteListCall? enums objBL resultTy
                      (callE "IxVMIO::read_info" [chE, keyAddr32]) with
                  | none => simp [hs] at h
                  | some body' =>
                    simp only [hs, Option.map_some, Option.some.injEq] at h; subst h
                    exact hwrap _ (streamToByteListCall?_plain
                      (by simp [callE, isPlainExpr, isPlainList, hch, byteListToAddr32Call?_plain hk]) hs)
    | ixvmReadTag =>
      simp only [compressionOpBody] at h
      cases params with
      | nil => cases h
      | cons p1 rest1 =>
        cases rest1 with
        | nil => cases h
        | cons p2 rest2 =>
          cases rest2 with
          | cons _ _ => cases h
          | nil =>
            dsimp only at h
            cases hu : unwrapScalarParam p1 with
            | none => simp [hu] at h
            | some ew =>
              rcases ew with ⟨chE, wrap⟩
              simp only [hu] at h
              obtain ⟨hch, hwrap⟩ := unwrapScalarParam_plain hu
              split at h
              · cases hw : wrapScalarResult resultTy (callE "IxVMIO::read_tag" [chE, vE p2.1]) with
                | none => simp [hw] at h
                | some out =>
                  simp only [hw, Option.map_some, Option.some.injEq] at h
                  subst h
                  exact hwrap _ (wrapScalarResult_plain hw (by simp [callE, isPlainExpr, isPlainList, hch, vE]))
              · cases hk : byteListToAddr32Call? enums objByteList? p2.1 p2.2 with
                | none => simp [hk] at h
                | some keyAddr32 =>
                  simp only [hk] at h
                  cases hw : wrapScalarResult resultTy
                      (callE "IxVMIO::read_tag" [chE, keyAddr32]) with
                  | none => simp [hw] at h
                  | some out =>
                    simp only [hw, Option.map_some, Option.some.injEq] at h
                    subst h
                    exact hwrap _ (wrapScalarResult_plain hw
                      (by simp [callE, isPlainExpr, isPlainList, hch, byteListToAddr32Call?_plain hk]))
    | ixvmReadStream =>
      simp only [compressionOpBody] at h
      cases params with
      | nil => cases h
      | cons p1 rest1 =>
        cases rest1 with
        | nil => cases h
        | cons p2 rest2 =>
          cases rest2 with
          | nil => cases h
          | cons p3 rest3 =>
            cases rest3 with
            | cons _ _ => cases h
            | nil =>
              dsimp only at h
              cases hu : unwrapScalarParams [p1, p2, p3] with
              | none => simp [hu] at h
              | some ew =>
                rcases ew with ⟨argEs, wrap⟩
                simp only [hu] at h
                obtain ⟨hargs, hwrap⟩ := unwrapScalarParams_plain hu
                split at h
                · injection h with h; subst h
                  exact hwrap _ (by simp [callE, isPlainExpr, hargs])
                · cases hs : streamToByteListCall? enums objByteList? resultTy
                      (callE "IxVMIO::read_stream" argEs) with
                  | none => simp [hs] at h
                  | some body' =>
                    simp only [hs, Option.map_some, Option.some.injEq] at h; subst h
                    exact hwrap _ (streamToByteListCall?_plain (by simp [callE, isPlainExpr, hargs]) hs)
    | starkReadChannel | starkReadByteStream | kzgReadChannel | kzgSizedChannel =>
      simp only [compressionOpBody] at h
      split at h
      · injection h with h; subst h
        simp [callE, isPlainExpr, isPlainList_paramVars]
      · cases h

theorem isPlainExpr_lowerCompressionCall (bindings : List CompressionBinding) (inlineOps : Bool)
    (nm : String) (targs : Option (List Lower.Ty)) (xs : List Expr) {xs' : List Expr}
    (hxs : isPlainList xs' = true) :
    isPlainExpr (lowerCompressionCall bindings inlineOps nm targs xs xs') = true := by
  unfold lowerCompressionCall
  split
  · split
    · next b _ =>
      split
      · simp [isPlainExpr, hxs]
      · cases hop : b.op with
        | goldilocks gop =>
          dsimp only
          split
          · simp [isPlainExpr, hxs]
          · cases he : compressionOpExpr (.goldilocks gop) xs' with
            | none => simp [Option.getD, isPlainExpr, hxs]
            | some e => exact compressionOp_plain he hxs
        | field fop =>
          dsimp only
          split
          · cases he : compressionOpExpr (.field fop) xs' with
            | none => simp [Option.getD, isPlainExpr, hxs]
            | some e => exact compressionOp_plain he hxs
          · split
            · next _ _ hd' rest' =>
              simp only [isPlainList, Bool.and_eq_true] at hxs
              cases he : compressionOpExpr (.field fop) rest' with
              | none => simp [Option.getD, isPlainExpr, isPlainList, hxs.1, hxs.2]
              | some e => exact compressionOp_plain he hxs.2
            · simp [isPlainExpr, hxs]
        | blake3 bop =>
          dsimp only
          cases he : compressionOpExpr (.blake3 bop) xs' with
          | none => simp [Option.getD, isPlainExpr, hxs]
          | some e => exact compressionOp_plain he hxs
        | witness wop =>
          dsimp only
          cases he : compressionOpExpr (.witness wop) xs' with
          | none => simp [Option.getD, isPlainExpr, hxs]
          | some e => exact compressionOp_plain he hxs
    · simp [isPlainExpr, hxs]
  · simp [isPlainExpr, hxs]

mutual

/-- `lowerCompressionExpr` preserves `Lower.isPlainExpr = true` on every expression. -/
theorem lowerCompressionExpr_plain (bindings : List CompressionBinding) (inlineOps : Bool) :
    ∀ (e : Expr), isPlainExpr e = true →
      isPlainExpr (lowerCompressionExpr bindings inlineOps e) = true
  | .call nm targs xs, h =>
    isPlainExpr_lowerCompressionCall bindings inlineOps nm targs xs
      (lowerCompressionExprList_plain bindings inlineOps xs h)
  | .tuple xs, h | .array xs, h | .construct _ _ _ xs, h | .constructAs _ _ _ xs, h
  | .record _ xs, h | .update _ xs, h | .builtin _ xs, h =>
    lowerCompressionExprList_plain bindings inlineOps xs h
  | .repeat x _, h | .index x _, h | .slice x _ _, h | .member x _, h
  | .project x _, h | .store x, h | .load x, h | .hint _ x _, h | .neg x, h =>
    lowerCompressionExpr_plain bindings inlineOps x h
  | .binary _ x y, h | .letValue _ x y, h => by
    simp only [isPlainExpr, Bool.and_eq_true] at h
    simp only [lowerCompressionExpr, isPlainExpr,
      lowerCompressionExpr_plain bindings inlineOps x h.1,
      lowerCompressionExpr_plain bindings inlineOps y h.2,
      Bool.and_self]
  | .matchValue s arms, h => by
    simp only [isPlainExpr, Bool.and_eq_true] at h
    simp only [lowerCompressionExpr, isPlainExpr,
      lowerCompressionExpr_plain bindings inlineOps s h.1,
      lowerCompressionArms_plain bindings inlineOps arms h.2,
      Bool.and_self]
  | .literal _, _ | .var _, _ => rfl
  | .global _ _, h | .control _ _, h => by simp [isPlainExpr] at h

theorem lowerCompressionExprList_plain (bindings : List CompressionBinding) (inlineOps : Bool) :
    ∀ (xs : List Expr), isPlainList xs = true →
      isPlainList (lowerCompressionExprList bindings inlineOps xs) = true
  | [], _ => rfl
  | x :: xs, h => by
    simp only [isPlainList, Bool.and_eq_true] at h
    simp only [lowerCompressionExprList, isPlainList,
      lowerCompressionExpr_plain bindings inlineOps x h.1,
      lowerCompressionExprList_plain bindings inlineOps xs h.2,
      Bool.and_self]

theorem lowerCompressionArms_plain (bindings : List CompressionBinding) (inlineOps : Bool) :
    ∀ (arms : List (Pat × Expr)), isPlainArms arms = true →
      isPlainArms (lowerCompressionArms bindings inlineOps arms) = true
  | [], _ => rfl
  | (_, b) :: rest, h => by
    simp only [isPlainArms, Bool.and_eq_true] at h
    simp only [lowerCompressionArms, isPlainArms,
      lowerCompressionExpr_plain bindings inlineOps b h.1,
      lowerCompressionArms_plain bindings inlineOps rest h.2,
      Bool.and_self]

end

private theorem mem_dedupFnsByName {seen : List String} :
    ∀ {xs : List Fn} {f : Fn}, f ∈ dedupFnsByName seen xs → f ∈ xs
  | [], _, h => by simp [dedupFnsByName] at h
  | g :: rest, f, h => by
    unfold dedupFnsByName at h
    split at h
    · exact List.mem_cons_of_mem _ (mem_dedupFnsByName h)
    · rcases List.mem_cons.mp h with rfl | hrest
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_dedupFnsByName hrest)

private theorem adaptersForFn_plain (enums : List Aiur.Generic.EnumDecl)
    (b : CompressionBinding) (f : Fn)
    (objByteList? : Option WitnessIO.DataByteListDesc := none) :
    ∀ g ∈ adaptersForFn enums b f objByteList?, isPlainExpr g.body = true := by
  intro g hg
  unfold adaptersForFn at hg
  dsimp only at hg
  generalize (if b.dropFirstParam then f.params.drop 1 else f.params) = ps at hg
  repeat any_goals split at hg
  all_goals first
    | cases hg
    | (exact byteListToStreamAdapters_plain _ _ _ g hg)
    | (exact streamToByteListAdapters_plain _ _ _ g hg)
    | (exact byteListToAddr32Adapters_plain _ _ _ g hg)
    | (rcases List.mem_append.mp hg with h1 | h2
       · exact byteListToAddr32Adapters_plain _ _ _ g h1
       · exact streamToByteListAdapters_plain _ _ _ g h2)

/-- `lowerCompressionFn` preserves `Lower.isPlainExpr = true`. -/
theorem lowerCompressionFn_plain (bindings : List CompressionBinding) (inlineOps : Bool) {f : Fn}
    (enums : List Aiur.Generic.EnumDecl := [])
    (objByteList? : Option WitnessIO.DataByteListDesc := none)
    (hf : isPlainExpr f.body = true) :
    isPlainExpr (lowerCompressionFn bindings inlineOps f enums objByteList?).body = true := by
  unfold lowerCompressionFn
  cases bindings.find? (·.fnName == f.name) with
  | none => exact lowerCompressionExpr_plain bindings inlineOps f.body hf
  | some b =>
    dsimp only
    cases htp : f.typeParams.isEmpty with
    | true =>
      simp only
      cases hbody : compressionOpBody b.op (if b.dropFirstParam then f.params.drop 1 else f.params)
          f.result enums objByteList? with
      | some body' => exact compressionOpBody_plain hbody
      | none => exact lowerCompressionExpr_plain bindings inlineOps f.body hf
    | false =>
      exact lowerCompressionExpr_plain bindings inlineOps f.body hf

/-- `lowerCompressionOps` (including optional `pruneUnreachable`) preserves
`Lower.isPlainExpr = true` on every surviving function body. -/
theorem lowerCompressionOps_plain (cfg : CompressionConfig) {fns : List Fn}
    (hfns : ∀ f ∈ fns, isPlainExpr f.body = true) :
    ∀ f ∈ lowerCompressionOps cfg fns, isPlainExpr f.body = true := by
  have hcore : ∀ f ∈ lowerCompressionOpsCore cfg fns, isPlainExpr f.body = true := by
    intro f hf
    unfold lowerCompressionOpsCore at hf
    dsimp only at hf
    split at hf
    · exact hfns f hf
    · rcases List.mem_append.mp hf with hmap | hadapt
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hmap
        exact lowerCompressionFn_plain _ _ _ _ (hfns g hg)
      · have hraw := mem_dedupFnsByName hadapt
        obtain ⟨g, _, hmem⟩ := List.mem_flatMap.mp hraw
        cases hfind : (cfg.bindings.filter (fun b => compressionOpEnabled cfg b.op)).find? (·.fnName == g.name) with
        | none => simp [hfind] at hmem
        | some b =>
          simp only [hfind] at hmem
          exact adaptersForFn_plain cfg.enums b g _ f hmem
  unfold lowerCompressionOps
  split
  · intro f hf
    unfold pruneUnreachable at hf
    exact hcore f (List.mem_filter.mp hf).1
  · exact hcore

private theorem findDataByteListSpec_nil (ty : Lower.Ty) :
    findDataByteListSpec [] ty = none := by
  cases ty with
  | named _ args => cases args <;> rfl
  | _ => rfl

private theorem none_orElse_none {α : Type} :
    (none : Option α).orElse (fun _ => none) = none := rfl

private theorem byteListToStreamCall?_nil (bs : String) (bsTy : Lower.Ty) :
    byteListToStreamCall? [] none bs bsTy = none := by
  unfold byteListToStreamCall?
  rw [findDataByteListSpec_nil]
  dsimp only
  split <;> rfl

private theorem byteListToStreamAdapters_nil (ty : Lower.Ty) :
    byteListToStreamAdapters [] none ty = [] := by
  unfold byteListToStreamAdapters
  rw [findDataByteListSpec_nil]
  dsimp only
  split <;> rfl

private theorem byteListToAddr32Adapters_nil (ty : Lower.Ty) :
    byteListToAddr32Adapters [] none ty = [] := by
  unfold byteListToAddr32Adapters
  rw [findDataByteListSpec_nil]
  dsimp only
  split <;> rfl

private theorem streamToByteListAdapters_nil (ty : Lower.Ty) :
    streamToByteListAdapters [] none ty = [] := by
  unfold streamToByteListAdapters
  rw [findDataByteListSpec_nil]
  dsimp only
  split <;> rfl

private theorem findSome?_eq_none_of {α β : Type} {f : α → Option β} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x = none) → xs.findSome? f = none
  | [], _ => rfl
  | x :: xs, h => by
    simp [List.findSome?, h x List.mem_cons_self,
      findSome?_eq_none_of (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem flatMap_eq_nil_of {α β : Type} {f : α → List β} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x = []) → xs.flatMap f = []
  | [], _ => rfl
  | x :: xs, h => by
    simp [List.flatMap_cons, h x List.mem_cons_self,
      flatMap_eq_nil_of (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- With no enum declarations (`enums = []`), no `ByteList` descriptor is inferred. -/
theorem inferObjByteListDesc?_nil (fns : List Fn) (bound : List (String × CompressionOp)) :
    inferObjByteListDesc? [] fns bound = none := by
  unfold inferObjByteListDesc?
  refine findSome?_eq_none_of ?_
  rintro ⟨nm, op⟩ _
  dsimp only
  cases fns.find? (·.name == nm) with
  | none => rfl
  | some fnDef =>
    dsimp only
    cases op with
    | field _ | goldilocks _ => rfl
    | blake3 bop =>
      cases bop with
      | compressInit | packDigest => rfl
      | hash =>
        simp only [findDataByteListSpec_nil, Option.map_none]
        cases fnDef.params with
        | nil => rfl
        | cons _ ps =>
          cases ps with
          | nil => simp [findDataByteListSpec_nil]
          | cons _ _ => rfl
      | hashWords =>
        cases fnDef.params with
        | nil => rfl
        | cons _ ps =>
          cases ps with
          | nil => simp [findDataByteListSpec_nil]
          | cons _ _ => rfl
    | witness wop =>
      cases wop with
      | starkReadChannel | starkReadByteStream | kzgReadChannel | kzgSizedChannel => rfl
      | ixvmReadClaim | ixvmReadStream => simp [findDataByteListSpec_nil]
      | ixvmReadChannel =>
        simp only [findDataByteListSpec_nil, Option.map_none]
        cases fnDef.params with
        | nil => rfl
        | cons _ ps =>
          cases ps with
          | nil => rfl
          | cons _ ps2 =>
            cases ps2 with
            | nil => simp [findDataByteListSpec_nil]
            | cons _ _ => rfl
      | ixvmReadTag =>
        cases fnDef.params with
        | nil => rfl
        | cons _ ps =>
          cases ps with
          | nil => rfl
          | cons _ ps2 =>
            cases ps2 with
            | nil => simp [findDataByteListSpec_nil]
            | cons _ _ => rfl

/-- With no enum declarations and no `ByteList` descriptor, `adaptersForFn` emits no adapters. -/
theorem adaptersForFn_nil (b : CompressionBinding) (f : Fn) :
    adaptersForFn [] b f none = [] := by
  unfold adaptersForFn
  split
  · rfl
  · cases b.op with
    | field _ | goldilocks _ => rfl
    | blake3 bop =>
      cases bop with
      | compressInit | packDigest => rfl
      | hash =>
        dsimp only
        cases (if b.dropFirstParam then f.params.drop 1 else f.params) with
        | nil => rfl
        | cons _ ps =>
          cases ps with
          | cons _ _ => rfl
          | nil =>
            simp only [findDataByteListSpec_nil, none_orElse_none, Option.map_none]
            split <;> simp [byteListToStreamAdapters_nil]
      | hashWords =>
        dsimp only
        cases (if b.dropFirstParam then f.params.drop 1 else f.params) with
        | nil => rfl
        | cons _ ps =>
          cases ps with
          | cons _ _ => rfl
          | nil =>
            split <;> simp [byteListToStreamAdapters_nil]
    | witness wop =>
      cases wop with
      | starkReadChannel | starkReadByteStream | kzgReadChannel | kzgSizedChannel => rfl
      | ixvmReadClaim =>
        dsimp only; split <;> simp [streamToByteListAdapters_nil]
      | ixvmReadChannel =>
        dsimp only
        cases (if b.dropFirstParam then f.params.drop 1 else f.params) with
        | nil => rfl
        | cons _ ps =>
          cases ps with
          | nil => rfl
          | cons _ ps2 =>
            cases ps2 with
            | cons _ _ => rfl
            | nil =>
              simp [findDataByteListSpec_nil,
                byteListToAddr32Adapters_nil, streamToByteListAdapters_nil]
      | ixvmReadTag =>
        dsimp only
        cases (if b.dropFirstParam then f.params.drop 1 else f.params) with
        | nil => rfl
        | cons _ ps =>
          cases ps with
          | nil => rfl
          | cons _ ps2 =>
            cases ps2 with
            | cons _ _ => rfl
            | nil => split <;> simp [byteListToAddr32Adapters_nil]
      | ixvmReadStream =>
        dsimp only
        cases (if b.dropFirstParam then f.params.drop 1 else f.params) with
        | nil => rfl
        | cons _ ps =>
          cases ps with
          | nil => rfl
          | cons _ ps2 =>
            cases ps2 with
            | nil => rfl
            | cons _ ps3 =>
              cases ps3 with
              | cons _ _ => rfl
              | nil => split <;> simp [streamToByteListAdapters_nil]

/-- With no enum declarations and no `ByteList` descriptor, `demandedAdapterFns` is empty. -/
theorem demandedAdapterFns_nil (active : List CompressionBinding) (fns : List Fn) :
    demandedAdapterFns [] active fns none = [] := by
  unfold demandedAdapterFns
  have hflat : (fns.flatMap fun f =>
      match active.find? (·.fnName == f.name) with
      | some b => adaptersForFn [] b f none
      | none => []) = [] := by
    refine flatMap_eq_nil_of fun f _ => ?_
    cases active.find? (·.fnName == f.name) with
    | none => rfl
    | some b => exact adaptersForFn_nil b f
  rw [hflat]; rfl

/-- When `cfg.enums = []`, `lowerCompressionOpsCore` appends no adapter functions and
delegates directly to `lowerCompressionFn` with default arguments. -/
theorem lowerCompressionOpsCore_nil_enums {cfg : CompressionConfig} (h : cfg.enums = [])
    (fns : List Fn) :
    lowerCompressionOpsCore cfg fns =
      let active := cfg.bindings.filter (fun b => compressionOpEnabled cfg b.op)
      if active.isEmpty then fns
      else fns.map (fun f => lowerCompressionFn active cfg.inlineOps f) := by
  unfold lowerCompressionOpsCore
  simp only [h, inferObjByteListDesc?_nil, demandedAdapterFns_nil, List.append_nil]

/-- When `enums = []` and `objByteList? = none`, `compressionOpBody (.blake3 .hash)` lowers
only the direct `Bytes::Stream → Bytes::Stream` signature to `Blake3::hash`. -/
theorem compressionOpBody_blake3_hash_nil (params : List (String × Lower.Ty))
    (resultTy : Lower.Ty) {body' : Expr}
    (h : compressionOpBody (.blake3 .hash) params resultTy = some body') :
    params.length = 1 ∧ body' = callE "Blake3::hash" (params.map fun p => vE p.1) := by
  cases params with
  | nil => simp [compressionOpBody] at h
  | cons p ps =>
    cases ps with
    | cons _ _ => simp [compressionOpBody] at h
    | nil =>
      rcases p with ⟨bs, bsTy⟩
      simp only [compressionOpBody, findDataByteListSpec_nil, none_orElse_none,
        Option.map_none, byteListToStreamCall?_nil] at h
      split at h
      · injection h with he; exact ⟨rfl, he.symm⟩
      · cases h

/-! ## Section 5: Custom Entry-Point Aliasing (`aliasEntry`, `--entry-name`, `--assert-ok`) -/

/-- Reserved module and signature names owned by the linked Formal Aiur standard
and compression libraries. Custom `--entry-name` modules may not collide with these. -/
def reservedLibraryNames : List String :=
  ["UInt8", "U8Signature", "UInt32", "U32Signature", "UInt64",
   "Lists", "Fields", "Bytes", "Blake3",
   "Goldilocks", "GoldilocksSignature", "U8Byte",
   "StarkIO", "KzgIO", "IxVMIO"]

/-- Parsed qualified entry-point name `modName::fnName`. -/
structure ParsedEntryName where
  modName : String
  fnName : String
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Qualified string `modName::fnName`. -/
def ParsedEntryName.qualified (p : ParsedEntryName) : String :=
  p.modName ++ "::" ++ p.fnName

/-- Parse and validate a custom `--entry-name "Module::fn_name"` (e.g.
`"CompressWrap::verify_root"`, `"CompressGL::verify_root"`,
`"CompressNarrowFixed::step_v1"`, `"CompressFinalNarrow::verify_accumulator_v1"`). -/
def parseEntryName (raw : String) : Except String ParsedEntryName := do
  match raw.splitOn "::" with
  | [modName, fnName] =>
    unless Aiur.Modules.simpleIdentifier modName do
      throw s!"invalid --entry-name module '{modName}' in '{raw}' (must be a valid Aiur identifier)"
    unless Aiur.Modules.simpleIdentifier fnName do
      throw s!"invalid --entry-name function '{fnName}' in '{raw}' (must be a valid Aiur identifier)"
    if reservedLibraryNames.contains modName then
      throw s!"--entry-name module '{modName}' collides with a reserved Aiur library module/signature"
    return { modName, fnName }
  | _ =>
    throw s!"invalid --entry-name '{raw}' (expected 'Module::fn_name')"

mutual

/-- Qualify unqualified local `Prog` nominal types (`Obj`, `D<id>`, `E<id>`) with
`"Prog::"` so they are valid in an external alias module (e.g. `CompressWrap`). -/
def qualifyProgTy : Lower.Ty → Lower.Ty
  | .named nm args =>
    let nm' := if hasDoubleColon nm.toList then nm else qualified nm
    .named nm' (qualifyProgTyList args)
  | .tuple ts => .tuple (qualifyProgTyList ts)
  | .array t n => .array (qualifyProgTy t) n
  | .ptr t => .ptr (qualifyProgTy t)
  | t => t

def qualifyProgTyList : List Lower.Ty → List Lower.Ty
  | [] => []
  | t :: ts => qualifyProgTy t :: qualifyProgTyList ts

end

/-- Standard assertion descriptor used by `--assert-ok` entry wrappers. -/
def assertOkAssertion : Aiur.Assertion :=
  { message := some "verifier returned non-1" }

/-- Body of an aliased entry function calling `targetQName` with `paramNames`:
* `assertOk = false`: direct passthrough `targetQName(p0, ..., pk)`
* `assertOk = true`: unit-returning assertion `assert_eq!(targetQName(p0, ..., pk), 1)` -/
def aliasEntryBody (targetQName : String) (paramNames : List String) (assertOk : Bool) : Expr :=
  let callTarget := callE targetQName (paramNames.map vE)
  if assertOk then
    .builtin (.assertEq assertOkAssertion) [callTarget, litE 1]
  else
    callTarget

/-- `aliasEntryBody` is always plain (`isPlainExpr = true`). -/
theorem isPlainExpr_aliasEntryBody (targetQName : String) (paramNames : List String)
    (assertOk : Bool) :
    isPlainExpr (aliasEntryBody targetQName paramNames assertOk) = true := by
  unfold aliasEntryBody
  cases assertOk <;> simp [callE, litE, isPlainExpr, isPlainList, isPlainList_vars]

/-- Complete specification of a custom entry-point alias emitted by `aliasEntry`. -/
structure AliasSpec where
  /-- Final exported entry name (e.g. `"CompressWrap::verify_root"` or `"Prog::main0"`). -/
  entry : String
  /-- Module owning `entry`. -/
  modName : String
  /-- Unqualified function name inside `modName`. -/
  fnName : String
  /-- Underlying lowered `Prog` entry (always `"Prog::main<i>"`). -/
  targetEntry : String
  /-- Parameter names of the aliased entry (distinct, matching `Prog::main<i>`). -/
  paramNames : List String
  /-- Whether `--assert-ok` wraps the return value with `assert_eq!(res, 1) -> ()`. -/
  assertOk : Bool
  /-- Whether an alias wrapper function was actually emitted (false for identity `Prog::main<i>`). -/
  hasWrapper : Bool
  /-- Possibly updated `Prog` module (unchanged whenever `modName ≠ "Prog"`). -/
  prog : Aiur.Generic.Program Nat
  /-- External wrapper module (e.g. `module CompressWrap { fn verify_root ... }`), if `modName ≠ "Prog"`. -/
  extraModule? : Option (Aiur.Modules.Module Nat)
  deriving Repr

/-- Emit a thin wrapper module/entry exporting `Prog::main<entryIdx>` under an optional
custom qualified name `--entry-name "Module::fn_name"` and optional `--assert-ok`
(`assert_eq!(result, 1) -> ()`) unit-returning ABI adapter.
* Keeps `Prog::main<entryIdx>` completely intact so `World.checkFunctions` and
  `aliasEntry_sound` hold without modifying any existing proof obligation.
* When `entryName? = none` and `assertOk = false`, returns the identity spec for
  `Prog::main<entryIdx>` with `extraModule? = none`.
* When `entryName? = none` and `assertOk = true`, emits a wrapper in module `"Verify"`
  (`"Verify::main<entryIdx>"`). -/
def aliasEntry (prog : Aiur.Generic.Program Nat) (entryIdx : Nat := 0)
    (entryName? : Option String := none) (assertOk : Bool := false) :
    Except String AliasSpec := do
  let targetLocal := entryName entryIdx
  let targetQ := qualified targetLocal
  let some origFn := prog.functions.find? (·.name == targetLocal)
    | throw s!"aliasEntry: missing entry function '{targetQ}'"
  unless origFn.typeParams.isEmpty do
    throw s!"aliasEntry: entry '{targetQ}' must be monomorphic"
  let paramNames := origFn.params.map Prod.fst
  unless allDistinct paramNames do
    throw s!"aliasEntry: entry '{targetQ}' has duplicate parameter names"
  if assertOk && origFn.result != .field then
    throw s!"aliasEntry: --assert-ok requires '{targetQ}' to return Field (e.g. unboxed Nat 1/0), got {reprStr origFn.result}"
  match entryName?, assertOk with
  | none, false =>
    return {
      entry := targetQ
      modName := moduleName
      fnName := targetLocal
      targetEntry := targetQ
      paramNames
      assertOk := false
      hasWrapper := false
      prog
      extraModule? := none
    }
  | _, _ =>
    let parsed : ParsedEntryName ← match entryName? with
      | some raw => parseEntryName raw
      | none => pure { modName := "Verify", fnName := targetLocal }
    if parsed.modName == moduleName then
      if parsed.fnName == targetLocal then
        if assertOk then
          throw s!"aliasEntry: --assert-ok cannot overwrite '{targetQ}' in place; pass a distinct --entry-name (e.g. CompressWrap::verify_root)"
        else
          return {
            entry := targetQ
            modName := moduleName
            fnName := targetLocal
            targetEntry := targetQ
            paramNames
            assertOk := false
            hasWrapper := false
            prog
            extraModule? := none
          }
      else
        if (Aiur.Modules.memberNames prog).contains parsed.fnName then
          throw s!"aliasEntry: '{parsed.qualified}' collides with an existing member of '{moduleName}'"
        let wrapperFn : Fn := {
          name := parsed.fnName
          typeParams := []
          params := origFn.params
          result := if assertOk then .tuple [] else origFn.result
          body := aliasEntryBody targetLocal paramNames assertOk
          isInline := false
        }
        let prog' : Aiur.Generic.Program Nat :=
          { prog with functions := prog.functions ++ [wrapperFn] }
        return {
          entry := parsed.qualified
          modName := parsed.modName
          fnName := parsed.fnName
          targetEntry := targetQ
          paramNames
          assertOk
          hasWrapper := true
          prog := prog'
          extraModule? := none
        }
    else
      let qualifiedParams := origFn.params.map fun (n, t) => (n, qualifyProgTy t)
      let qualifiedResult := if assertOk then .tuple [] else qualifyProgTy origFn.result
      let wrapperFn : Fn := {
        name := parsed.fnName
        typeParams := []
        params := qualifiedParams
        result := qualifiedResult
        body := aliasEntryBody targetQ paramNames assertOk
        isInline := false
      }
      let wrapperMod : Aiur.Modules.Module Nat := {
        name := parsed.modName
        body := .definitions { program := { functions := [wrapperFn] } }
      }
      return {
        entry := parsed.qualified
        modName := parsed.modName
        fnName := parsed.fnName
        targetEntry := targetQ
        paramNames
        assertOk
        hasWrapper := true
        prog
        extraModule? := some wrapperMod
      }

/-- Executable check verifying that the elaborated `Generic.Source F` contains the
aliased entry function matching `spec` (non-instantiated symbol, no type params,
matching distinct parameter names, and exact `aliasEntryBody` calling `spec.targetEntry`). -/
def checkAliasEntry {F : Type} [Field F] [DecidableEq F]
    (s : Aiur.Generic.Source F) (spec : AliasSpec) : Bool :=
  if !spec.hasWrapper then true
  else
    decide (spec.entry.toList.head? ≠ some '$') &&
    allDistinct spec.paramNames &&
    match s.program.findFunction? spec.entry with
    | some f =>
      f.typeParams.isEmpty &&
      (f.params.map Prod.fst == spec.paramNames) &&
      (f.body == (aliasEntryBody spec.targetEntry spec.paramNames spec.assertOk).map (Nat.cast : Nat → F))
    | none => false

/-! ### Certified Backward & Forward Soundness of `aliasEntry` (Zero `sorry`) -/

section AliasSoundness

variable {F : Type} [Field F] [DecidableEq F]

private theorem find_zip_of_nodup {α β : Type} [DecidableEq α]
    {ks : List α} {vs : List β} (hnodup : ks.Nodup) (hlen : ks.length = vs.length)
    {k : α} {v : β} (hmem : (k, v) ∈ ks.zip vs) :
    (ks.zip vs).find? (·.1 == k) = some (k, v) := by
  induction ks generalizing vs with
  | nil => simp at hmem
  | cons a ks ih =>
    cases vs with
    | nil => simp at hlen
    | cons b vs =>
      simp only [List.nodup_cons] at hnodup
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.zip_cons_cons, List.mem_cons] at hmem
      rcases hmem with hhead | htail
      · injection hhead with hka hvb
        subst hka; subst hvb
        simp
      · have hkMem : k ∈ ks := (List.of_mem_zip htail).1
        have hne : a ≠ k := fun heq => hnodup.1 (heq ▸ hkMem)
        have hbeq : (a == k) = false := beq_false_of_ne hne
        simp only [List.zip_cons_cons, List.find?_cons, hbeq]
        exact ih hnodup.2 hlen htail

private theorem evalArgs_vars_of_zip_suffix
    {world : World F} {locals : Environment F Nat}
    {ks : List String} {vs : List (SourceValue F)}
    (hlookup : ∀ k v, (k, v) ∈ ks.zip vs → locals.find? (·.1 == k) = some (k, v))
    (hlen : ks.length = vs.length) {h : Heap F} :
    ∀ {vals : List (SourceValue F)} {h' : Heap F},
      EvalArgs world [] locals (ks.map fun n => (Expr.var n : Aiur.Generic.Expr F)) h vals h' →
      vals = vs ∧ h' = h := by
  induction ks generalizing vs h with
  | nil =>
    cases vs with
    | nil =>
      intro vals h' ev
      cases ev
      exact ⟨rfl, rfl⟩
    | cons _ _ => simp at hlen
  | cons k ks ih =>
    cases vs with
    | nil => simp at hlen
    | cons v vs =>
      intro vals h' ev
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      cases ev with
      | cons evHead evTail =>
        obtain ⟨hlk, rfl⟩ := evalExpr_var_inv evHead
        have hkv : locals.find? (·.1 == k) = some (k, v) :=
          hlookup k v (by simp [List.zip_cons_cons])
        rw [hkv] at hlk
        injection hlk with hpair
        injection hpair with _ hvEq
        subst hvEq
        have hlookupTail : ∀ k' v', (k', v') ∈ ks.zip vs → locals.find? (·.1 == k') = some (k', v') :=
          fun k' v' hmem => hlookup k' v' (by simp [List.zip_cons_cons, hmem])
        obtain ⟨rfl, rfl⟩ := ih hlookupTail hlen evTail
        exact ⟨rfl, rfl⟩

private theorem evalArgs_vars_of_zip_fwd
    {world : World F} {locals : Environment F Nat}
    {ks : List String} {vs : List (SourceValue F)}
    (hlookup : ∀ k v, (k, v) ∈ ks.zip vs → locals.find? (·.1 == k) = some (k, v))
    (hlen : ks.length = vs.length) (h : Heap F) :
    EvalArgs world [] locals (ks.map fun n => (Expr.var n : Aiur.Generic.Expr F)) h vs h := by
  induction ks generalizing vs with
  | nil =>
    cases vs with
    | nil => exact .nil
    | cons _ _ => simp at hlen
  | cons k ks ih =>
    cases vs with
    | nil => simp at hlen
    | cons v vs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hkv : locals.find? (·.1 == k) = some (k, v) :=
        hlookup k v (by simp [List.zip_cons_cons])
      have hlookupTail : ∀ k' v', (k', v') ∈ ks.zip vs → locals.find? (·.1 == k') = some (k', v') :=
        fun k' v' hmem => hlookup k' v' (by simp [List.zip_cons_cons, hmem])
      exact .cons (.var hkv) (ih hlookupTail hlen)

omit [DecidableEq F] in
private theorem map_vE_cast (paramNames : List String) :
    (paramNames.map vE).map (Aiur.Generic.Expr.map (Nat.cast : Nat → F)) =
      paramNames.map (fun n => (Aiur.Generic.Expr.var n : Aiur.Generic.Expr F)) := by
  induction paramNames with
  | nil => rfl
  | cons _ rest ih => simp [vE, Aiur.Generic.Expr.map, ih]

/-- **Backward soundness of passthrough `aliasEntry` (`assertOk = false`)**:
when `paramNames.Nodup`, any derivation of the aliased entry on `vs` gives a derivation
of `Prog::main<i>` on the exact same `vs`, with `vs.length = paramNames.length`. -/
theorem aliasEntry_passthrough_sound
    {world : World F} {aliasQName targetQName : String}
    {paramNames : List String}
    (hDistinct : paramNames.Nodup)
    (hFn : WorldHasFn world aliasQName paramNames
      ((aliasEntryBody targetQName paramNames false).map (Nat.cast : Nat → F)))
    {vs : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (evAlias : EvalFn world aliasQName vs h r h') :
    vs.length = paramNames.length ∧ EvalFn world targetQName vs h r h' := by
  have hPlain : isPlainExpr ((aliasEntryBody targetQName paramNames false).map (Nat.cast : Nat → F)) = true := by
    rw [isPlainExpr_map]; exact isPlainExpr_aliasEntryBody targetQName paramNames false
  obtain ⟨hlen, evBody⟩ := evalFn_plain_inv hFn hPlain evAlias
  simp only [aliasEntryBody, Bool.false_eq_true, ↓reduceIte, callE, Aiur.Generic.Expr.map] at evBody
  cases evBody with
  | call evArgs evCallee =>
    rw [map_vE_cast] at evArgs
    have hlookup : ∀ k v, (k, v) ∈ paramNames.zip vs → (paramNames.zip vs).find? (·.1 == k) = some (k, v) :=
      fun _ _ hmem => find_zip_of_nodup hDistinct hlen.symm hmem
    obtain ⟨rfl, rfl⟩ := evalArgs_vars_of_zip_suffix hlookup hlen.symm evArgs
    have hInst : instanceName [] targetQName (some []) = targetQName := by
      simp [instanceName, Instance.symbol]
    rw [hInst] at evCallee
    exact ⟨hlen, evCallee⟩

/-- **Forward completeness of passthrough `aliasEntry` (`assertOk = false`)**. -/
theorem aliasEntry_passthrough_complete
    {world : World F} {aliasQName targetQName : String}
    {paramNames : List String} {vs : List (SourceValue F)}
    (hDistinct : paramNames.Nodup)
    (hlen : vs.length = paramNames.length)
    (hPrep : world.prepare aliasQName vs = .ok ([], paramNames.zip vs,
      ((aliasEntryBody targetQName paramNames false).map (Nat.cast : Nat → F))))
    {h h' : Heap F} {r : SourceValue F}
    (evTarget : EvalFn world targetQName vs h r h') :
    EvalFn world aliasQName vs h r h' := by
  have hlookup : ∀ k v, (k, v) ∈ paramNames.zip vs → (paramNames.zip vs).find? (·.1 == k) = some (k, v) :=
    fun _ _ hmem => find_zip_of_nodup hDistinct hlen.symm hmem
  have evArgs : EvalArgs world [] (paramNames.zip vs)
      ((paramNames.map vE).map (Aiur.Generic.Expr.map (Nat.cast : Nat → F))) h vs h := by
    rw [map_vE_cast]
    exact evalArgs_vars_of_zip_fwd hlookup hlen.symm h
  have hInst : instanceName [] targetQName (some []) = targetQName := by
    simp [instanceName, Instance.symbol]
  have evBody : EvalExpr world [] (paramNames.zip vs)
      ((aliasEntryBody targetQName paramNames false).map (Nat.cast : Nat → F)) h r h' := by
    simp only [aliasEntryBody, Bool.false_eq_true, ↓reduceIte, callE, Aiur.Generic.Expr.map]
    exact .call evArgs (by rwa [hInst])
  exact .intro hPrep evBody

/-- **Backward soundness of `--assert-ok` `aliasEntry` (`assertOk = true`)**:
any derivation of the asserting wrapper entry on `vs` produces `r = .tuple []` (unit)
and implies a derivation of `Prog::main<i>` returning `.field 1` with final heap `h'`. -/
theorem aliasEntry_assertOk_sound
    {world : World F} {aliasQName targetQName : String}
    {paramNames : List String}
    (hDistinct : paramNames.Nodup)
    (hFn : WorldHasFn world aliasQName paramNames
      ((aliasEntryBody targetQName paramNames true).map (Nat.cast : Nat → F)))
    {vs : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (evAlias : EvalFn world aliasQName vs h r h') :
    vs.length = paramNames.length ∧ r = .tuple [] ∧ EvalFn world targetQName vs h (.field 1) h' := by
  have hPlain : isPlainExpr ((aliasEntryBody targetQName paramNames true).map (Nat.cast : Nat → F)) = true := by
    rw [isPlainExpr_map]; exact isPlainExpr_aliasEntryBody targetQName paramNames true
  obtain ⟨hlen, evBody⟩ := evalFn_plain_inv hFn hPlain evAlias
  simp only [aliasEntryBody, ↓reduceIte, callE, litE, Aiur.Generic.Expr.map, List.map, Nat.cast_one] at evBody
  cases evBody with
  | builtin evItems hApp =>
    cases evItems with
    | cons evCall evRest =>
      cases evRest with
      | cons evOne evNil =>
        cases evNil
        obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evOne
        simp only [Builtin.apply] at hApp
        obtain ⟨_, rfl, rfl⟩ := evalAssertEq_ok.mp hApp
        cases evCall with
        | call evArgs evCallee =>
          rw [map_vE_cast] at evArgs
          have hlookup : ∀ k v, (k, v) ∈ paramNames.zip vs → (paramNames.zip vs).find? (·.1 == k) = some (k, v) :=
            fun _ _ hmem => find_zip_of_nodup hDistinct hlen.symm hmem
          obtain ⟨rfl, rfl⟩ := evalArgs_vars_of_zip_suffix hlookup hlen.symm evArgs
          have hInst : instanceName [] targetQName (some []) = targetQName := by
            simp [instanceName, Instance.symbol]
          rw [hInst] at evCallee
          exact ⟨hlen, rfl, evCallee⟩

/-- **Forward completeness of `--assert-ok` `aliasEntry` (`assertOk = true`)**. -/
theorem aliasEntry_assertOk_complete
    {world : World F} {aliasQName targetQName : String}
    {paramNames : List String} {vs : List (SourceValue F)}
    (hDistinct : paramNames.Nodup)
    (hlen : vs.length = paramNames.length)
    (hPrep : world.prepare aliasQName vs = .ok ([], paramNames.zip vs,
      ((aliasEntryBody targetQName paramNames true).map (Nat.cast : Nat → F))))
    {h h' : Heap F}
    (evTarget : EvalFn world targetQName vs h (.field 1) h') :
    EvalFn world aliasQName vs h (.tuple []) h' := by
  have hlookup : ∀ k v, (k, v) ∈ paramNames.zip vs → (paramNames.zip vs).find? (·.1 == k) = some (k, v) :=
    fun _ _ hmem => find_zip_of_nodup hDistinct hlen.symm hmem
  have evArgs : EvalArgs world [] (paramNames.zip vs)
      ((paramNames.map vE).map (Aiur.Generic.Expr.map (Nat.cast : Nat → F))) h vs h := by
    rw [map_vE_cast]
    exact evalArgs_vars_of_zip_fwd hlookup hlen.symm h
  have hInst : instanceName [] targetQName (some []) = targetQName := by
    simp [instanceName, Instance.symbol]
  have evCall : EvalExpr world [] (paramNames.zip vs)
      (.call targetQName (some []) ((paramNames.map vE).map (Aiur.Generic.Expr.map (Nat.cast : Nat → F))))
      h (.field 1) h' :=
    .call evArgs (by rwa [hInst])
  have evOne : EvalExpr world [] (paramNames.zip vs) (.literal (1 : F)) h' (.field (1 : F)) h' :=
    .literal
  have hApp : (Builtin.assertEq assertOkAssertion).apply [(.field (1 : F)), (.field (1 : F))] =
      .ok (.tuple []) := by
    simp [Builtin.apply, evalAssertEq, Value.pointerFree]
  have evBody : EvalExpr world [] (paramNames.zip vs)
      ((aliasEntryBody targetQName paramNames true).map (Nat.cast : Nat → F)) h (.tuple []) h' := by
    simp only [aliasEntryBody, ↓reduceIte, callE, litE, Aiur.Generic.Expr.map, List.map, Nat.cast_one]
    exact .builtin (.cons evCall (.cons evOne .nil)) hApp
  exact .intro hPrep evBody

/-- **Certified backward soundness of custom entry-point aliasing (`aliasEntry_sound`)**:
for any aliased entry (passthrough or `--assert-ok`), any successful derivation of
the custom entry implies a matching derivation of `Prog::main<i>` on the exact same
arguments (and with result `.field 1` and unit return `.tuple []` when `assertOk = true`). -/
theorem aliasEntry_sound
    {world : World F} {aliasQName targetQName : String}
    {paramNames : List String} {assertOk : Bool}
    (hDistinct : paramNames.Nodup)
    (hFn : WorldHasFn world aliasQName paramNames
      ((aliasEntryBody targetQName paramNames assertOk).map (Nat.cast : Nat → F)))
    {vs : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn world aliasQName vs h r h') :
    if assertOk then
      r = .tuple [] ∧ EvalFn world targetQName vs h (.field 1) h'
    else
      EvalFn world targetQName vs h r h' := by
  cases assertOk
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact (aliasEntry_passthrough_sound hDistinct hFn ev).2
  · simp only [↓reduceIte]
    exact (aliasEntry_assertOk_sound hDistinct hFn ev).2

/-- Executable-check bridge: if `checkAliasEntry s spec = true` on a prepared
`Generic.Source F` (for a wrapped `spec`), then `aliasEntry_sound` holds directly
on `s.world`. -/
theorem aliasEntry_sound_of_check
    {s : Aiur.Generic.Source F} {spec : AliasSpec}
    (hWrap : spec.hasWrapper = true)
    (hChk : checkAliasEntry s spec = true)
    {vs : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn s.world spec.entry vs h r h') :
    if spec.assertOk then
      r = .tuple [] ∧ EvalFn s.world spec.targetEntry vs h (.field 1) h'
    else
      EvalFn s.world spec.targetEntry vs h r h' := by
  unfold checkAliasEntry at hChk
  simp only [hWrap, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
    decide_eq_true_eq] at hChk
  obtain ⟨⟨hNoDollar, hDistB⟩, hFind⟩ := hChk
  have hDistinct : spec.paramNames.Nodup := (allDistinct_iff_nodup spec.paramNames).mp hDistB
  have hFn : WorldHasFn s.world spec.entry spec.paramNames
      ((aliasEntryBody spec.targetEntry spec.paramNames spec.assertOk).map (Nat.cast : Nat → F)) :=
    World.worldHasFn_of_check s hNoDollar hFind
  exact aliasEntry_sound hDistinct hFn ev

end AliasSoundness

/-! ## Section 6: Library Usage Scans & Deduplicated Multi-Field Linker (`linkedProgramWith`) -/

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

/-- True iff any function in `fns` references `Goldilocks::*`. -/
def usesGoldilocksLibrary (fns : List Fn) : Bool :=
  fns.any (fnHasPrefix "Goldilocks::")

/-- True iff any function in `fns` references `Blake3::*`. -/
def usesBlake3Library (fns : List Fn) : Bool :=
  fns.any (fnHasPrefix "Blake3::")

/-- True iff any function in `fns` references `StarkIO::*`. -/
def usesStarkIOLibrary (fns : List Fn) : Bool :=
  fns.any (fnHasPrefix "StarkIO::")

/-- True iff any function in `fns` references `KzgIO::*`. -/
def usesKzgIOLibrary (fns : List Fn) : Bool :=
  fns.any (fnHasPrefix "KzgIO::")

/-- True iff any function in `fns` references `IxVMIO::*`. -/
def usesIxvmIOLibrary (fns : List Fn) : Bool :=
  fns.any (fnHasPrefix "IxVMIO::")

/-- Multi-field library linking configuration for `linkedProgramWith`. -/
structure LinkConfig where
  /-- Link `Aiur.Library.Field.Goldilocks.Emulated` instead of native
  `Aiur.Library.Field.Goldilocks` (required over BN254 / BLS12-381). -/
  emulateGoldilocks : Bool := false
  /-- Link `Aiur.Library.Blake3` (and its U32/U64/List/Field/Bytes dependencies). -/
  linkBlake3 : Bool := false
  /-- Link `WitnessIO` (`StarkIO`, `KzgIO`, `IxVMIO`) for witness channels. -/
  witnessIO : Bool := false
  /-- Optional custom entry-point alias specification from `aliasEntry`. -/
  aliasSpec? : Option AliasSpec := none
  deriving Repr

/-- Deduplicated `Modules.Program Nat` composition for a `TypedLower.LoweredProgram`
under `LinkConfig`. Each Aiur library module and signature is appended at most once
in dependency order, guaranteeing `Aiur.Modules.validate` never encounters duplicate
modules or signatures for any combination of flags over Goldilocks, BN254, or BLS12-381. -/
def linkedProgramNat (cfg : LinkConfig) (lp : LoweredProgram) : Aiur.Modules.Program Nat :=
  let prog := match cfg.aliasSpec? with
    | some spec => spec.prog
    | none => lp.program
  let fns := prog.functions
  let needBlake3 := cfg.linkBlake3 || usesBlake3Library fns
  let needGoldilocks := cfg.emulateGoldilocks || usesGoldilocksLibrary fns
  let needStarkIO := cfg.witnessIO || usesStarkIOLibrary fns
  let needKzgIO := cfg.witnessIO || usesKzgIOLibrary fns
  let needIxvmIO := cfg.witnessIO || usesIxvmIOLibrary fns
  let needBytes := needBlake3 || needStarkIO || needKzgIO || needIxvmIO || fns.any (fnHasPrefix "Bytes::")
  let needLists := needBytes || needBlake3 || needStarkIO || needKzgIO || needIxvmIO || fns.any (fnHasPrefix "Lists::")
  let needU64 := lp.tier == .u64 || needBlake3
  let needU32 := lp.tier == .u32 || needU64 || needKzgIO || needIxvmIO
  let needU8 := needU32 || needGoldilocks || needBytes || needStarkIO || needIxvmIO
  let needU8Byte := lp.tier == .byte256
  let needFields := usesFieldsLibrary fns || needBlake3 || needGoldilocks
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
  let progMod : Aiur.Modules.Program Nat :=
    { modules := [{ name := moduleName, body := .definitions { program := prog } }] }
  let acc := acc.append progMod
  match cfg.aliasSpec?.bind (·.extraModule?) with
  | some extraMod => acc.append { modules := [extraMod] }
  | none => acc

/-- Specialize `linkedProgramNat` over any prime field `F` (`Goldilocks`, `BN254 Fr`,
`BLS12-381 Fr`, or arbitrary `ZMod p`). -/
def linkedProgramWith (F : Type) [NatCast F] (cfg : LinkConfig) (lp : LoweredProgram) :
    Aiur.Modules.Program F :=
  (linkedProgramNat cfg lp).toField F

/-- Executable world check for compression-linked programs: checks any custom
`AliasSpec` wrapper and checks `Blake3` / `StarkIO` / `KzgIO` / `IxVMIO` library worlds
whenever they are referenced by `lp`. -/
def checkCompressionWorld {F : Type} [Field F] [DecidableEq F]
    (s : Aiur.Generic.Source F) (lp : LoweredProgram)
    (aliasSpec? : Option AliasSpec := none) : Bool :=
  let aliasOk := match aliasSpec? with
    | some spec => checkAliasEntry s spec
    | none => true
  let fns := lp.program.functions
  let blake3Ok := !usesBlake3Library fns || Blake3Spec.checkBlake3World s
  let starkIoOk := !usesStarkIOLibrary fns || WitnessIO.checkStarkIOFunctions s
  let kzgIoOk := !usesKzgIOLibrary fns || WitnessIO.checkKzgIOFunctions s
  let ixvmIoOk := !usesIxvmIOLibrary fns || WitnessIO.checkIxvmIOFunctions s
  aliasOk && blake3Ok && starkIoOk && kzgIoOk && ixvmIoOk

end IxCC.AiurBackend.CompressionIntrinsics

namespace IxCC.AiurBackend.CompiledCert

open Aiur Aiur.Generic
open IxCC.Lam.Erase.Proof (CheckedProgram)
open IxCC.AiurBackend.Lower IxCC.AiurBackend.Claim

/-! ## Aliased / Compression-Linked Typed Artifact Certificate (`AliasedTypedCert`) -/

/-- **Certificate of an aliased, compression-linked typed `IxCCAiur` artifact**
(e.g., `--entry-name IxVM::verify_claim --assert-ok --link-blake3 --witness-io`):
pins `TypedLower.lowerProgram`, `TypedBackward.natCoreProgram`, `TypedWorld.checkTypedWorld`,
the entry-alias specification (`spec`) together with `CompressionIntrinsics.checkCompressionWorld`
(covering `checkAliasEntry`, `Blake3`, `StarkIO`, `KzgIO`, and `IxVMIO` whenever referenced),
`checkDepthPlan`, the selected aliased entry `spec.entry`, and the pure-Lean BLAKE3 digest of
the serialized `.ixa` bytes. -/
structure AliasedTypedCert {P : Fir.Program} {shapeCert : Fir.Shape.ShapeCert}
    {sched : Schedule.CircuitSchedule} {lp : TypedLower.LoweredProgram}
    {moduleProg : Aiur.Modules.Program G}
    (prepared : Aiur.Modules.Prepared moduleProg) (entryIdx : Nat) where
  lowered : TypedLower.lowerProgram P shapeCert sched = .ok lp
  natCoreOk : TypedBackward.natCoreProgram P shapeCert = true
  worldOk : TypedWorld.checkTypedWorld prepared.environment.source lp = true
  spec : CompressionIntrinsics.AliasSpec
  hasWrapper : spec.hasWrapper = true
  targetEq : spec.targetEntry = qualified (entryName entryIdx)
  compressionWorldOk :
    CompressionIntrinsics.checkCompressionWorld prepared.environment.source lp (some spec) = true
  id : String → Except String Nat
  compiled : Aiur.Optimized.ModulesArtifact prepared
  physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact
  dcfg : Aiur.Optimized.Depth.Config
  measures : Aiur.Optimized.Depth.Structural.Plan
  plan : Aiur.Optimized.Grouping.Plan
    (Aiur.Optimized.Depth.system dcfg physical.system) id
  depthPlanOk : physical.checkDepthPlan compiled.circuit.inlined.program dcfg measures plan = true
  external : String
  entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances
  selected : prepared.find? external = some entry
  entryNameEq : entry.resolved.name = spec.entry
  artifactKind : ArtifactKind
  artifactBytes : ByteArray
  artifactDigest : Ixon.Address
  digestEq : artifactDigest = Ixon.Address.blake3Pure artifactBytes

/-- `checkCompressionWorld` implies `checkAliasEntry` for the certificate's alias wrapper. -/
theorem AliasedTypedCert.checkAliasEntry_eq_true
    {P : Fir.Program} {shapeCert : Fir.Shape.ShapeCert}
    {sched : Schedule.CircuitSchedule} {lp : TypedLower.LoweredProgram}
    {moduleProg : Aiur.Modules.Program G} {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat}
    (cert : AliasedTypedCert (P := P) (shapeCert := shapeCert) (sched := sched) (lp := lp) prepared i) :
    CompressionIntrinsics.checkAliasEntry prepared.environment.source cert.spec = true := by
  have h := cert.compressionWorldOk
  unfold CompressionIntrinsics.checkCompressionWorld at h
  simp only [Bool.and_eq_true, and_assoc] at h
  exact h.1

/-- `checkCompressionWorld` implies `WitnessIO.checkIxvmIOFunctions` whenever `IxVMIO` is referenced. -/
theorem AliasedTypedCert.checkIxvmIO_eq_true
    {P : Fir.Program} {shapeCert : Fir.Shape.ShapeCert}
    {sched : Schedule.CircuitSchedule} {lp : TypedLower.LoweredProgram}
    {moduleProg : Aiur.Modules.Program G} {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat}
    (cert : AliasedTypedCert (P := P) (shapeCert := shapeCert) (sched := sched) (lp := lp) prepared i)
    (hUse : CompressionIntrinsics.usesIxvmIOLibrary lp.program.functions = true) :
    WitnessIO.checkIxvmIOFunctions prepared.environment.source = true := by
  have h := cert.compressionWorldOk
  unfold CompressionIntrinsics.checkCompressionWorld at h
  simp only [hUse, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
  exact h.2

/-- Rows accepted by an aliased certified plan's `checkMemo` yield a Formal Aiur
`EvalFn` derivation of `cert.spec.entry` on `prepared.environment.source.world`. -/
theorem AliasedTypedCert.evalFn_alias_of_checkMemo
    {P : Fir.Program} {shapeCert : Fir.Shape.ShapeCert}
    {sched : Schedule.CircuitSchedule} {lp : TypedLower.LoweredProgram}
    {moduleProg : Aiur.Modules.Program G} {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat}
    (cert : AliasedTypedCert (P := P) (shapeCert := shapeCert) (sched := sched) (lp := lp) prepared i)
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {args : List (Aiur.SourceValue G)} {result : Aiur.Value G}
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase cert.dcfg root =
      Aiur.Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)} (bound : rows.length ≤ 2 ^ 39)
    (checked : cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues cert.compiled.specialized.program.enums wires
      (Aiur.entryValues args))
    (decoded : output.decode cert.compiled.specialized.program.enums = some result) :
    ∃ (value : Aiur.SourceValue G) (heap : Aiur.Heap G),
      Aiur.Generic.SourceSemantics.EvalFn prepared.environment.source.world
        cert.spec.entry args [] value heap ∧
      Aiur.Represents ((Aiur.Circuit.Erasure.typedROM cert.compiled.circuit.system rom).decode
        cert.compiled.specialized.program.enums) heap value result := by
  obtain ⟨certified, bits, activated⟩ :=
    Aiur.Optimized.Physical.Prepared.checkDepthPlan_sound cert.depthPlanOk
  obtain ⟨value, heap, hevalMod, hrep⟩ :=
    prepared.depth_grouped_activated_heap_sound cert.compiled cert.physical certified bits
      cert.plan activated cert.selected valid signed rooted outside bound
      Aiur.Optimized.Depth.goldilocks_characteristic checked arguments decoded
  obtain ⟨entry', hsel', hevalFn⟩ := hevalMod
  rw [cert.selected, Option.some.injEq] at hsel'
  subst hsel'
  rw [cert.entryNameEq] at hevalFn
  exact ⟨value, heap, hevalFn, hrep⟩

/-- **Certified aliased `--assert-ok` artifact claim (`IxVM::verify_claim(as) -> ()`),
read at the source (escape-free via `Progress.checkShape`)**: any accepted trace of
`cert.spec.entry` on Goldilocks field arguments `as` directly implies that the source
program evaluates on `as.map ZMod.val` to observable `Nat` `1`. -/
theorem AliasedTypedCert.accepted_assertOk_nat
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {shapeCert : Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lp : TypedLower.LoweredProgram} {moduleProg : Aiur.Modules.Program G}
    {prepared : Aiur.Modules.Prepared moduleProg} {i : Nat} {g : Fir.FunId}
    (cert : AliasedTypedCert (P := f.fir) (shapeCert := shapeCert) (sched := sched) (lp := lp) prepared i)
    (hAssert : cert.spec.assertOk = true)
    (hexp : f.fir.exports[i]? = some g)
    {retR : TypedRep.Rep} (hret : lp.exportReps[i]? = some retR) (hfn : retR.isFieldNat = true)
    {as : List G} {result : Aiur.Value G}
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase cert.dcfg root =
      Aiur.Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)} (bound : rows.length ≤ 2 ^ 39)
    (checked : cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues cert.compiled.specialized.program.enums wires
      (Aiur.entryValues (as.map Value.field)))
    (decoded : output.decode cert.compiled.specialized.program.enums = some result)
    (hcov : f.Covered c (i, as.map ZMod.val))
    {shapes : SrcShape.Cert} (hshape : Progress.checkShape f.src shapes i as.length = true) :
    ∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .ok v ∧
      Sem.Lang.obs (S := CheckedProgram) v = some (.nat 1) := by
  obtain ⟨_, _, evAlias, _⟩ :=
    cert.evalFn_alias_of_checkMemo valid signed rooted outside bound checked arguments decoded
  have hal := CompressionIntrinsics.aliasEntry_sound_of_check
    cert.hasWrapper cert.checkAliasEntry_eq_true evAlias
  simp only [hAssert, ↓reduceIte, cert.targetEq] at hal
  obtain ⟨_, evTarget⟩ := hal
  obtain ⟨ns, w, hns, hargs, hrepGet, htvr, hsrc⟩ :=
    TypedClaim.typed_entry_source_sound_checked hf cert.natCoreOk cert.lowered
      TypedGadgets.fieldCompatible64_goldilocks cert.worldOk hexp evTarget
      (fun ns hnsEq => by
        have hlen : ns.length = as.length := by
          have h := congrArg List.length hnsEq
          simp only [List.length_map] at h
          exact h.symm
        exact Progress.neverStuck_of_checkShape (ns := ns) (by rw [hlen]; exact hshape))
  have hretEq : TypedRep.repOf f.fir shapeCert (TypedRep.scanFeatures f.fir) (shapeCert.fn g).ret = retR := by
    rw [hrepGet, Option.some.injEq] at hret
    exact hret
  rw [hretEq] at htvr
  have hvals : as.map ZMod.val = ns := vals_of_fields hns hargs
  rw [hvals] at hcov ⊢
  obtain ⟨n, _, hn, rfl, hveq⟩ := htvr.fieldNat_inv hfn
  have hcast : ((n : Nat) : G) = ((1 : Nat) : G) := by
    rw [Nat.cast_one]
    exact Value.field.inj hveq.symm
  have hn1 : n = 1 := by
    have hv := congrArg ZMod.val hcast
    rwa [val_natCast_lt hn, val_natCast_lt (by decide)] at hv
  subst hn1
  obtain ⟨k, v, hk, hobs⟩ := hsrc hcov
  exact ⟨k, v, hk, Eq.trans hobs (obs_nat 1)⟩

/--
info: 'IxCC.AiurBackend.CompiledCert.AliasedTypedCert.evalFn_alias_of_checkMemo' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms AliasedTypedCert.evalFn_alias_of_checkMemo

/--
info: 'IxCC.AiurBackend.CompiledCert.AliasedTypedCert.accepted_assertOk_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms AliasedTypedCert.accepted_assertOk_nat

end IxCC.AiurBackend.CompiledCert
