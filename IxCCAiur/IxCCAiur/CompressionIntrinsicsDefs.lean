import IxCCAiur.FieldLower
import IxCCAiur.WitnessIO
import IxCCAiur.Blake3Core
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
  | toU64Bytes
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
  | "goldilocks.to_u64_bytes" => some .toU64Bytes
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
  | .toU64Bytes => "goldilocks.to_u64_bytes"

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
  | .toU64Bytes => "Goldilocks::gl_to_bytes"

/-- Operand arity of a `GoldilocksOp` (counting each `ExtGoldilocks = [Field; 3]` as 1). -/
def GoldilocksOp.arity : GoldilocksOp → Nat
  | .add | .sub | .mul | .eq | .extAdd | .extSub | .extMul => 2
  | .neg | .inv | .isZero | .extInv | .toU64Bytes => 1

/-- True iff `op` operates on cubic extension elements `ExtGoldilocks = [Field; 3]`. -/
def GoldilocksOp.isExt : GoldilocksOp → Bool
  | .extAdd | .extSub | .extMul | .extInv => true
  | _ => false

/-- BLAKE3 block and stream operations backed by `Aiur.Library.Blake3` + `Blake3Spec`. -/
inductive Blake3Op where
  | compressInit
  | compress
  | mmcsCompress
  | hash
  | hashWords
  | packDigest
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Parse `@[circuit_intrinsic "blake3.*"]` into a `Blake3Op`. -/
def Blake3Op.ofIntrinsicName? : String → Option Blake3Op
  | "blake3.compress_init" => some .compressInit
  | "blake3.compress" | "blake3.compress_cv" => some .compress
  | "blake3.mmcs_compress" => some .mmcsCompress
  | "blake3.hash" => some .hash
  | "blake3.hash_words" => some .hashWords
  | "blake3.pack_digest" => some .packDigest
  | _ => none

/-- Canonical `@[circuit_intrinsic "..."]` name of a `Blake3Op`. -/
def Blake3Op.intrinsicName : Blake3Op → String
  | .compressInit => "blake3.compress_init"
  | .compress => "blake3.compress"
  | .mmcsCompress => "blake3.mmcs_compress"
  | .hash => "blake3.hash"
  | .hashWords => "blake3.hash_words"
  | .packDigest => "blake3.pack_digest"

/-- Target qualified function name in `Aiur.Library.Blake3`. -/
def Blake3Op.qualifiedCall : Blake3Op → String
  | .compressInit => "Blake3::compress_init"
  | .compress => "Blake3::compress"
  | .mmcsCompress => "Blake3::compress_init"
  | .hash => "Blake3::hash"
  | .hashWords => "Blake3::hash"
  | .packDigest => "Blake3::pack_digest"

/-- Operand arity of a `Blake3Op`. -/
def Blake3Op.arity : Blake3Op → Nat
  | .compressInit => 5
  | .compress => 6
  | .mmcsCompress => 2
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
  | ixvmReadChannelWords
  | ixvmReadTagWords
  | ixvmReadAuthClaim
  | ixvmReadAuthChannel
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
  | "ixvm.io.read_channel_words" => some .ixvmReadChannelWords
  | "ixvm.io.read_tag_words" => some .ixvmReadTagWords
  | "ixvm.io.read_auth_claim" => some .ixvmReadAuthClaim
  | "ixvm.io.read_auth_channel" => some .ixvmReadAuthChannel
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
  | .ixvmReadChannelWords => "ixvm.io.read_channel_words"
  | .ixvmReadTagWords => "ixvm.io.read_tag_words"
  | .ixvmReadAuthClaim => "ixvm.io.read_auth_claim"
  | .ixvmReadAuthChannel => "ixvm.io.read_auth_channel"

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
  | .ixvmReadChannelWords => "IxVMIO::read_info_words"
  | .ixvmReadTagWords => "IxVMIO::read_tag_words"
  | .ixvmReadAuthClaim => "IxVMIO::read_claim"
  | .ixvmReadAuthChannel => "IxVMIO::read_info_words"

/-- Operand arity of a `WitnessOp`. -/
def WitnessOp.arity : WitnessOp → Nat
  | .starkReadChannel | .kzgReadChannel | .kzgSizedChannel => 1
  | .ixvmReadChannel | .ixvmReadTag => 2
  | .starkReadByteStream | .ixvmReadStream => 3
  | .ixvmReadClaim | .ixvmReadAuthClaim => 8
  | .ixvmReadChannelWords | .ixvmReadTagWords | .ixvmReadAuthChannel => 9

/-- True iff `op` targets `IxVMIO::*`. -/
def WitnessOp.isIxvm : WitnessOp → Bool
  | .ixvmReadClaim | .ixvmReadChannel | .ixvmReadTag | .ixvmReadStream
  | .ixvmReadChannelWords | .ixvmReadTagWords | .ixvmReadAuthClaim | .ixvmReadAuthChannel => true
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

/-- Matched monomorphic 1-constructor 3-field cubic extension struct enum
(e.g. `StarkWire.ExtGl`), tracking whether each coefficient is `.field` (`false`)
or boxed `Obj` (`true`). -/
structure ExtGlStructSpec where
  enumName : String
  mkCtor : String
  isObj0 : Bool := false
  isObj1 : Bool := false
  isObj2 : Bool := false
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Inspect `enums` for a monomorphic 1-constructor 3-field cubic extension struct whose
three fields are each `Field` (`false`) or boxed `Obj` (`true`). -/
def findExtGlStructSpec (enums : List Aiur.Generic.EnumDecl) (ty : Lower.Ty) :
    Option ExtGlStructSpec :=
  match ty with
  | .named nm [] =>
    match enums.find? (·.name == nm) with
    | some ed =>
      if ed.typeParams.isEmpty then
        match ed.constructors with
        | [cMk] =>
          match cMk.fields with
          | [t0, t1, t2] =>
            if (t0 == .field || t0 == Lower.objTy) &&
               (t1 == .field || t1 == Lower.objTy) &&
               (t2 == .field || t2 == Lower.objTy) then
              some { enumName := nm, mkCtor := cMk.name
                     isObj0 := t0 == Lower.objTy
                     isObj1 := t1 == Lower.objTy
                     isObj2 := t2 == Lower.objTy }
            else none
          | _ => none
        | _ => none
      else none
    | none => none
  | _ => none

/-- Matched monomorphic 1-constructor `n`-word `UInt32::U32` struct enum
(e.g. `StarkWire.Digest32` for `n = 8`, `StarkWire.Block16` for `n = 16`). -/
structure U32StructSpec where
  enumName : String
  mkCtor : String
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Inspect `enums` for a monomorphic 1-constructor `n`-word `UInt32::U32` struct. -/
def findU32StructSpec (enums : List Aiur.Generic.EnumDecl) (n : Nat) (ty : Lower.Ty) :
    Option U32StructSpec :=
  match ty with
  | .named nm [] =>
    match enums.find? (·.name == nm) with
    | some ed =>
      if ed.typeParams.isEmpty then
        match ed.constructors with
        | [cMk] =>
          if cMk.fields == List.replicate n TypedRep.u32Ty then
            some { enumName := nm, mkCtor := cMk.name }
          else none
        | _ => none
      else none
    | none => none
  | _ => none

/-- Matched monomorphic 1-constructor `n`-field scalar struct enum
(e.g. `StarkWire.Digest32` for `n = 8`, `StarkWire.Block16` for `n = 16` when
`UInt32` lowers to `.field` or boxed `Obj`), tracking per-field `Obj` boxing. -/
structure FieldWordsStructSpec where
  enumName : String
  mkCtor : String
  isObjs : List Bool
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Inspect `enums` for a monomorphic 1-constructor `n`-field scalar struct whose `n` fields
are each unboxed `Field` (`false`) or boxed `Obj` (`true`). -/
def findFieldWordsStructSpec (enums : List Aiur.Generic.EnumDecl) (n : Nat) (ty : Lower.Ty) :
    Option FieldWordsStructSpec :=
  match ty with
  | .named nm [] =>
    match enums.find? (·.name == nm) with
    | some ed =>
      if ed.typeParams.isEmpty then
        match ed.constructors with
        | [cMk] =>
          if cMk.fields.length == n && cMk.fields.all (fun t => t == .field || t == Lower.objTy) then
            some { enumName := nm, mkCtor := cMk.name, isObjs := cMk.fields.map (· == Lower.objTy) }
          else none
        | _ => none
      else none
    | none => none
  | _ => none

/-- Matched monomorphic 1-constructor 4-field byte-digest struct enum (e.g. `StarkWire.DigestBytes`)
whose four fields are identical 1-constructor 8-byte structs (`U64Bytes`, unboxed `Field` or boxed
`Obj`). -/
structure DigestBytesStructSpec where
  enumName : String
  mkCtor : String
  u64Desc : WitnessIO.DigestWordsDesc
  u64IsObjs : List Bool
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Inspect `enums` for a monomorphic 1-constructor 4-field `DigestBytes` struct enum whose four
fields share one 1-constructor 8-byte `U64Bytes` struct enum. -/
def findDigestBytesStructSpec (enums : List Aiur.Generic.EnumDecl) (ty : Lower.Ty) :
    Option DigestBytesStructSpec :=
  match ty with
  | .named nm [] =>
    match enums.find? (·.name == nm) with
    | some ed =>
      if ed.typeParams.isEmpty then
        match ed.constructors with
        | [cMk] =>
          match cMk.fields with
          | [t0, t1, t2, t3] =>
            if t0 == t1 && t0 == t2 && t0 == t3 then
              match findDigestWordsSpec enums t0 with
              | some (u64Desc, u64IsObjs) =>
                some { enumName := nm, mkCtor := cMk.name, u64Desc := u64Desc, u64IsObjs := u64IsObjs }
              | none => none
            else none
          | _ => none
        | _ => none
      else none
    | none => none
  | _ => none

private def limbsByteTy : Lower.Ty := .named "Lists::List" [TypedRep.u64Ty]

/-- Inspect `enums` for a monomorphic 2-constructor `ByteList` enum whose byte head was
promoted to multi-limb `Lists::List<UInt64::U64>` by `BigNatLower`. -/
def findLimbsByteListDesc (enums : List Aiur.Generic.EnumDecl) (ty : Lower.Ty) :
    Option WitnessIO.DataByteListDesc :=
  match ty with
  | .named nm [] =>
    match enums.find? (·.name == nm) with
    | some ed =>
      if ed.typeParams.isEmpty && ed.constructors.length == 2 then
        match ed.constructors.find? (·.fields.isEmpty),
              ed.constructors.find? (fun c => c.fields == [limbsByteTy, .ptr (.named nm [])]) with
        | some cNil, some cCons =>
          some { enumName := nm, nilCtor := cNil.name, consCtor := cCons.name }
        | _, _ => none
      else none
    | none => none
  | _ => none

def limbsByteListToStreamName (d : WitnessIO.DataByteListDesc) : String :=
  "_ixvm_limbs_" ++ d.enumName ++ "_to_stream"

def limbsByteListToStreamBody (d : WitnessIO.DataByteListDesc) : Expr :=
  let pNil : Pat := .construct (.named d.enumName []) d.nilCtor []
  let pCons (b r : String) : Pat := .construct (.named d.enumName []) d.consCtor [.bind b, .bind r]
  Lower.matchE (vE "xs")
    [(pNil, callE "IxVMIO::stream_nil" []),
     (pCons "b0" "r1",
      callE "IxVMIO::stream_cons"
        [callE "KernelPrim::klimbs_to_field" [vE "b0"],
         callE (limbsByteListToStreamName d) [.load (vE "r1")]])]

def limbsByteListToStreamFn (d : WitnessIO.DataByteListDesc) : Fn :=
  { name := limbsByteListToStreamName d
    params := [("xs", .named d.enumName [])]
    result := WitnessIO.byteStreamTy
    isInline := false
    body := limbsByteListToStreamBody d }

theorem isPlainExpr_limbsByteListToStreamBody (d : WitnessIO.DataByteListDesc) :
    isPlainExpr (limbsByteListToStreamBody d) = true := rfl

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
    match findLimbsByteListDesc enums bsTy with
    | some dLimbs => some (callE (limbsByteListToStreamName dLimbs) [vE bs])
    | none =>
      if bsTy == Lower.objTy then
        objByteList?.map fun dObj => callE (WitnessIO.objSpineToStreamName dObj) [vE bs]
      else none

private def byteListToStreamAdapters (enums : List Aiur.Generic.EnumDecl)
    (objByteList? : Option WitnessIO.DataByteListDesc) (bsTy : Lower.Ty) : List Fn :=
  match findDataByteListSpec enums bsTy with
  | some dIn => dataByteListToStreamFnsOf dIn
  | none =>
    match findLimbsByteListDesc enums bsTy with
    | some dLimbs => [limbsByteListToStreamFn dLimbs]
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
      | .witness .ixvmReadClaim | .witness .ixvmReadStream
      | .witness .ixvmReadChannelWords | .witness .ixvmReadAuthClaim
      | .witness .ixvmReadAuthChannel => fromTy fnDef.result
      | .witness .ixvmReadTagWords => none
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

private def unwrapDigestWordsParam (enums : List Aiur.Generic.EnumDecl)
    (p : String × Lower.Ty) : Option (List Expr × (Expr → Expr)) :=
  match findDigestWordsSpec enums p.2 with
  | none => none
  | some (dKey, isObjs) =>
    let varNames := (List.range 8).map fun i => "_dw_" ++ p.1 ++ "_" ++ String.ofList (Lower.natDigits i)
    let pats : List Pat := (List.range 8).map fun i =>
      let v := varNames[i]?.getD "_dw"
      if isObjs[i]?.getD false then Lower.pN (.bind v) else .bind v
    let pat : Pat := .construct (.named dKey.enumName []) dKey.mkCtor pats
    some (varNames.map vE, fun body => .letValue pat (vE p.1) body)

private def unwrapChannelWordsArgs (enums : List Aiur.Generic.EnumDecl)
    (params : List (String × Lower.Ty)) : Option (Expr × List Expr × (Expr → Expr)) :=
  match params with
  | [pCh, pKey] =>
    match unwrapScalarParam pCh, unwrapDigestWordsParam enums pKey with
    | some (chE, wrapCh), some (wordEs, wrapKey) =>
      some (chE, wordEs, fun body => wrapCh (wrapKey body))
    | _, _ => none
  | [pCh, p0, p1, p2, p3, p4, p5, p6, p7] =>
    match unwrapScalarParams [pCh, p0, p1, p2, p3, p4, p5, p6, p7] with
    | some (chE :: wordEs, wrap) => some (chE, wordEs, wrap)
    | _ => none
  | _ => none

def assertWordsEq8 (digVar : String) : List Expr → Nat → Expr → Expr
  | [], _, body => body
  | w :: ws, i, body =>
    Lower.seqE
      (.builtin (.assertEq (Lower.assertion "ixvm.io.auth digest mismatch"))
        [.index (vE digVar) i, w])
      (assertWordsEq8 digVar ws (i + 1) body)

def authStreamExpr (streamExpr : Expr) (expectedWords : List Expr)
    (outOfStream : Expr) : Expr :=
  letE "_auth_s" streamExpr <|
  letE "_auth_dig" (callE "Blake3::pack_digest" [callE "Blake3::hash" [vE "_auth_s"]]) <|
  assertWordsEq8 "_auth_dig" expectedWords 0 outOfStream

private def finishStreamResult (enums : List Aiur.Generic.EnumDecl)
    (objByteList? : Option WitnessIO.DataByteListDesc)
    (resultTy : Lower.Ty) (raw : Expr) : Option Expr :=
  if resultTy == WitnessIO.byteStreamTy then some raw
  else streamToByteListCall? enums objByteList? resultTy raw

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
  /-- Ambient prime modulus used to guard parametric-modulus `field.*` (`dropFirstParam = true`)
  lowering in `lowerCompressionProgram` / `*ForModulus` entry points. -/
  ambientModulus : Nat := FieldLower.goldilocksModulus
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
/-- Exact return type `[UInt32::U32; 8]` of `Aiur.Library.Blake3`'s `Blake3::hash`. -/
private def blake3DigestTy : Lower.Ty := .array (.named "UInt32::U32" []) 8

/-- Inline Formal Aiur expression for a `CompressionOp` given operand expressions.
Delegates `.field` to `FieldLower.fieldOpExpr`, and lowers direct `.goldilocks`,
`.blake3`, and `.witness` ops to their corresponding certified library calls. -/
def compressionOpExpr : CompressionOp → List Expr → Option Expr
  | .field fop, xs => fieldOpExpr fop xs
  | .goldilocks gop, xs =>
    if gop == .toU64Bytes then none
    else if xs.length == gop.arity then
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
    | .compress | .mmcsCompress | .hashWords => none
    | _ => if xs.length == bop.arity then some (callE bop.qualifiedCall xs) else none
  | .witness wop, xs =>
    if wop.isIxvm then none
    else if xs.length == wop.arity then some (callE wop.qualifiedCall xs) else none

/-- Pattern destructuring a nominal 3-field cubic extension struct into `(v0, v1, v2)`. -/
def extGlStructPat (s : ExtGlStructSpec) (v0 v1 v2 : String) : Pat :=
  .construct (.named s.enumName []) s.mkCtor
    [ if s.isObj0 then Lower.pN (.bind v0) else .bind v0
    , if s.isObj1 then Lower.pN (.bind v1) else .bind v1
    , if s.isObj2 then Lower.pN (.bind v2) else .bind v2 ]

/-- Wrap a `[Field; 3]` expression into a nominal 3-field cubic extension struct. -/
def wrapExtGlStructResult (s : ExtGlStructSpec) (raw : Expr) : Expr :=
  letE "_cg_ext" raw <|
    .construct s.enumName (some []) s.mkCtor
      [ if s.isObj0 then Lower.natE (.index (vE "_cg_ext") 0) else .index (vE "_cg_ext") 0
      , if s.isObj1 then Lower.natE (.index (vE "_cg_ext") 1) else .index (vE "_cg_ext") 1
      , if s.isObj2 then Lower.natE (.index (vE "_cg_ext") 2) else .index (vE "_cg_ext") 2 ]

/-- Wrap an 8-byte `[UInt8::U8; 8]` expression (from `Goldilocks::gl_to_bytes` or `UInt64::U64`)
into a nominal 1-constructor 8-field `U64Bytes` struct enum (`{ b0..b7 : Nat }`),
unwrapping each `UInt8::U8` via `UInt8::to_field` and boxing into `Obj::N` when flagged. -/
def wrapU64BytesResult (d : WitnessIO.DigestWordsDesc) (isObjs : List Bool) (raw : Expr) : Expr :=
  letE "_cg_u64b" raw <|
    .construct d.enumName (some []) d.mkCtor
      ((List.range 8).map fun i =>
        let b := callE "UInt8::to_field" [.index (vE "_cg_u64b") i]
        if isObjs.getD i false then Lower.natE b else b)

/-- Pattern destructuring an `n`-word `UInt32::U32` struct into `prefix_0 .. prefix_{n-1}`. -/
def u32StructPat (s : U32StructSpec) (pfx : String) (n : Nat) : Pat :=
  .construct (.named s.enumName []) s.mkCtor
    ((List.range n).map fun i => .bind (pfx ++ String.ofList (Lower.natDigits i)))

/-- Wrap an 8-word `[UInt32::U32; 8]` expression into a nominal `Digest32` struct. -/
def wrapDigest32Result (s : U32StructSpec) (raw : Expr) : Expr :=
  letE "_b3_out" raw <|
    .construct s.enumName (some []) s.mkCtor
      ((List.range 8).map fun i => .index (vE "_b3_out") i)

/-- Lowered body of a 6-argument `blake3.compress` (`(cv, m, ctrLo, ctrHi, blockLen, flags) → Digest32`):
unpacks `(cv, m, ctrLo, ctrHi, blockLen, flags)`, assembles the 8-byte `U64` counter from
`UInt32::to_bytes(ctrLo) ‖ UInt32::to_bytes(ctrHi)`, converts `blockLen` and `flags` via
`Blake3::pack_word`, and calls the 5-argument `Blake3::compress(cv, m, counter, blockLen, flags)`. -/
def blake3CompressStructBody (sCv sM sOut : U32StructSpec)
    (cv m ctrLo ctrHi blockLen flags : String) : Expr :=
  let cvArr : Expr :=
    .array ((List.range 8).map fun i => vE ("_b3_c" ++ String.ofList (Lower.natDigits i)))
  let mArr : Expr :=
    .array ((List.range 16).map fun i => vE ("_b3_m" ++ String.ofList (Lower.natDigits i)))
  let ctrArr : Expr :=
    .array (([0, 1, 2, 3].map fun i => .index (vE "_b3_lob") i) ++
            ([0, 1, 2, 3].map fun i => .index (vE "_b3_hib") i))
  let rawCall : Expr :=
    callE "Blake3::compress"
      [cvArr, mArr, ctrArr,
       callE "Blake3::pack_word" [vE "_b3_len"],
       callE "Blake3::pack_word" [vE "_b3_fl"]]
  let pat : Pat := .tuple
    [ u32StructPat sCv "_b3_c" 8
    , u32StructPat sM "_b3_m" 16
    , .bind "_b3_lo", .bind "_b3_hi", .bind "_b3_len", .bind "_b3_fl" ]
  let rhs : Expr := .tuple [vE cv, vE m, vE ctrLo, vE ctrHi, vE blockLen, vE flags]
  .letValue pat rhs <|
    letE "_b3_lob" (callE "UInt32::to_bytes" [vE "_b3_lo"]) <|
    letE "_b3_hib" (callE "UInt32::to_bytes" [vE "_b3_hi"]) <|
      wrapDigest32Result sOut rawCall

/-- Pattern destructuring an `n`-field scalar struct into `prefix_0 .. prefix_{n-1}`,
unwrapping `Obj::N` on fields marked `isObjs.getD i false = true`. -/
def fieldWordsStructPat (s : FieldWordsStructSpec) (pfx : String) (n : Nat) : Pat :=
  .construct (.named s.enumName []) s.mkCtor
    ((List.range n).map fun i =>
      let nm := pfx ++ String.ofList (Lower.natDigits i)
      if s.isObjs.getD i false then Lower.pN (.bind nm) else .bind nm)

/-- Wrap an 8-word `[UInt32::U32; 8]` expression into a nominal `.field`/`Obj`-word
`Digest32` struct via `Blake3::pack_digest`. -/
def wrapFieldDigest32Result (d : WitnessIO.DigestWordsDesc) (isObjs : List Bool) (raw : Expr) : Expr :=
  letE "_b3_ws" (callE "Blake3::pack_digest" [raw])
    (WitnessIO.fields8ToDigestWordsMixedExpr d isObjs "_b3_ws")

/-- Lowered body of a 6-argument `blake3.compress` when `UInt32` values lower to `.field`
(or boxed `Obj`): unpacks the 8 `cv` fields, 16 `m` fields, and `(ctrLo, ctrHi)` via
`UInt32::from_field` / `UInt32::to_bytes`, invokes 5-argument
`Blake3::compress(cv, m, counter, blockLen, flags)`, and repacks the 8 output words via
`Blake3::pack_digest` into `dOut`. -/
def blake3CompressFieldStructBody (sCv sM : FieldWordsStructSpec)
    (dOut : WitnessIO.DigestWordsDesc) (outIsObjs : List Bool)
    (cv m ctrLo ctrHi blockLen flags : String)
    (loIsObj hiIsObj lenIsObj flIsObj : Bool) : Expr :=
  let cvArr : Expr := .array ((List.range 8).map fun i =>
    callE "UInt32::from_field" [vE ("_b3_c" ++ String.ofList (Lower.natDigits i))])
  let mArr : Expr := .array ((List.range 16).map fun i =>
    callE "UInt32::from_field" [vE ("_b3_m" ++ String.ofList (Lower.natDigits i))])
  let ctrArr : Expr :=
    .array (([0, 1, 2, 3].map fun i => .index (vE "_b3_lob") i) ++
            ([0, 1, 2, 3].map fun i => .index (vE "_b3_hib") i))
  let rawCall : Expr :=
    callE "Blake3::compress" [cvArr, mArr, ctrArr, vE "_b3_len", vE "_b3_fl"]
  let scPat (isObj : Bool) (nm : String) : Pat :=
    if isObj then Lower.pN (.bind nm) else .bind nm
  let pat : Pat := .tuple
    [ fieldWordsStructPat sCv "_b3_c" 8
    , fieldWordsStructPat sM "_b3_m" 16
    , scPat loIsObj "_b3_lo", scPat hiIsObj "_b3_hi",
      scPat lenIsObj "_b3_len", scPat flIsObj "_b3_fl" ]
  let rhs : Expr := .tuple [vE cv, vE m, vE ctrLo, vE ctrHi, vE blockLen, vE flags]
  .letValue pat rhs <|
    letE "_b3_lob" (callE "UInt32::to_bytes" [callE "UInt32::from_field" [vE "_b3_lo"]]) <|
    letE "_b3_hib" (callE "UInt32::to_bytes" [callE "UInt32::from_field" [vE "_b3_hi"]]) <|
      wrapFieldDigest32Result dOut outIsObjs rawCall

/-- Exact 32 little-endian bytes of the Protocol `v6` BLAKE3 `derive_key_context` chaining value
for `"multi-stark/v6/merkle/compress"` (`0xCC4D7633`, `0xF8492FEC`, `0x5704B1FD`, `0x2D69A6B5`,
`0xA871EBB5`, `0x6439610D`, `0x89E86BE6`, `0x02E22A34`). -/
def v6MerkleCompressCvBytes : List Nat :=
  [ 51, 118,  77, 204
  , 236,  47,  73, 248
  , 253, 177,   4,  87
  , 181, 166, 105,  45
  , 181, 235, 113, 168
  ,  13,  97,  57, 100
  , 230, 107, 232, 137
  ,  52,  42, 226,   2 ]

/-- Pattern destructuring a 4×8-byte `DigestBytes` struct into 32 scalar byte variables
`pfx ++ "0"` .. `pfx ++ "31"`, unwrapping `Obj::N` on fields marked `u64IsObjs.getD j false`. -/
def digestBytesStructPat (s : DigestBytesStructSpec) (pfx : String) : Pat :=
  .construct (.named s.enumName []) s.mkCtor
    ((List.range 4).map fun w =>
      .construct (.named s.u64Desc.enumName []) s.u64Desc.mkCtor
        ((List.range 8).map fun j =>
          let nm := pfx ++ String.ofList (Lower.natDigits (8 * w + j))
          if s.u64IsObjs.getD j false then Lower.pN (.bind nm) else .bind nm))

/-- Reinterpret a 32-byte `[UInt8::U8; 32]` variable as 8 `UInt32::U32` expressions via
`UInt32::from_bytes`. -/
def u32WordsFromAddrVar (arrVar : String) : List Expr :=
  (List.range 8).map fun w =>
    callE "UInt32::from_bytes"
      [.array ((List.range 4).map fun j => .index (vE arrVar) (4 * w + j))]

/-- Construct a 4×8-byte `DigestBytes` struct directly from a `[Field; 32]` variable `fsVar`,
wrapping `Obj::N` on fields marked `u64IsObjs.getD j false`. -/
def wrapDigestBytesResult (s : DigestBytesStructSpec) (fsVar : String) : Expr :=
  .construct s.enumName (some []) s.mkCtor
    ((List.range 4).map fun w =>
      .construct s.u64Desc.enumName (some []) s.u64Desc.mkCtor
        ((List.range 8).map fun j =>
          let e := .index (vE fsVar) (8 * w + j)
          if s.u64IsObjs.getD j false then Lower.natE e else e))

/-- Lowered body of 2-argument `blake3.mmcs_compress` (`(a b : DigestBytes) → DigestBytes`):
validates all 64 input bytes via `Blake3::address_from_fields`, invokes
`Blake3::compress_init(v6MerkleCompressCv, a ‖ b, 0, 64, 75)` directly on bytes (zero `UInt32`
pack/unpack arithmetic), and wraps `Blake3::address_to_fields (Blake3::digest_bytes ...)` back into
`sOut`. -/
def blake3MmcsCompressBody (sA sB sOut : DigestBytesStructSpec) (a b : String) : Expr :=
  let aArr : Expr :=
    .array ((List.range 32).map fun i => vE ("_b3_a" ++ String.ofList (Lower.natDigits i)))
  let bArr : Expr :=
    .array ((List.range 32).map fun i => vE ("_b3_b" ++ String.ofList (Lower.natDigits i)))
  let cvArr : Expr := .array (v6MerkleCompressCvBytes.map litE)
  let cvWords : Expr := .array (u32WordsFromAddrVar "_b3_cv")
  let mWords : Expr := .array (u32WordsFromAddrVar "_b3_ab" ++ u32WordsFromAddrVar "_b3_bb")
  let ctrArr : Expr := .array (List.replicate 8 (vE "_b3_z"))
  let rawCall : Expr :=
    callE "Blake3::address_to_fields"
      [callE "Blake3::digest_bytes"
        [callE "Blake3::compress_init" [cvWords, mWords, ctrArr, litE 64, litE 75]]]
  .letValue (.tuple [digestBytesStructPat sA "_b3_a", digestBytesStructPat sB "_b3_b"])
    (.tuple [vE a, vE b]) <|
    letE "_b3_cv" (callE "Blake3::address_from_fields" [cvArr]) <|
    letE "_b3_ab" (callE "Blake3::address_from_fields" [aArr]) <|
    letE "_b3_bb" (callE "Blake3::address_from_fields" [bArr]) <|
    letE "_b3_z" (callE "UInt8::from_field" [litE 0]) <|
    letE "_b3_fs" rawCall <|
      wrapDigestBytesResult sOut "_b3_fs"

/-- Function-body lowering for a `CompressionOp` given typed parameter declarations,
return type, and optional `Prog` enum declarations (for exact `ByteList`/`DigestWords`/
`ExtGl`/`Digest32`/`Block16` adaptation on `ixvm.io.*`, `goldilocks.ext_*`, and `blake3.*`). -/
def compressionOpBody (op : CompressionOp) (params : List (String × Lower.Ty))
    (resultTy : Lower.Ty) (enums : List Aiur.Generic.EnumDecl := [])
    (objByteList? : Option WitnessIO.DataByteListDesc := none)
    (byteListAsStream : Bool := false) : Option Expr :=
  match op with
  | .field fop =>
    if resultTy == .field && params.all (fun p => p.2 == .field) then
      fieldOpBody fop (params.map Prod.fst)
    else none
  | .goldilocks gop =>
    if gop == .toU64Bytes then
      match params, findDigestWordsSpec enums resultTy with
      | [(v, vTy)], some (dOut, isObjs) =>
        if vTy == TypedRep.u64Ty then
          some (wrapU64BytesResult dOut isObjs (vE v))
        else
          match unwrapScalarParam (v, vTy) with
          | some (vE', wrap) =>
            some (wrap (wrapU64BytesResult dOut isObjs (callE "Goldilocks::gl_to_bytes" [vE'])))
          | none => none
      | _, _ => none
    else if !gop.isExt then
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
        else match findExtGlStructSpec enums resultTy with
          | some sRes => some (wrapExtGlStructResult sRes raw)
          | none => none
      match gop.arity, params with
      | 2, [(a, ta), (b, tb)] =>
        if ta == extArrayTy && tb == extArrayTy then
          callArr [vE a, vE b]
        else if ta == extTupleTy && tb == extTupleTy then
          callArr [
            .array [.project (vE a) 0, .project (vE a) 1, .project (vE a) 2],
            .array [.project (vE b) 0, .project (vE b) 1, .project (vE b) 2]]
        else match findExtGlStructSpec enums ta, findExtGlStructSpec enums tb with
          | some sa, some sb =>
            (callArr [
              .array [vE "_cg_a0", vE "_cg_a1", vE "_cg_a2"],
              .array [vE "_cg_b0", vE "_cg_b1", vE "_cg_b2"]]).map fun body =>
              .letValue
                (.tuple [extGlStructPat sa "_cg_a0" "_cg_a1" "_cg_a2",
                         extGlStructPat sb "_cg_b0" "_cg_b1" "_cg_b2"])
                (.tuple [vE a, vE b])
                body
          | _, _ => none
      | 1, [(a, ta)] =>
        if ta == extArrayTy then
          callArr [vE a]
        else if ta == extTupleTy then
          callArr [.array [.project (vE a) 0, .project (vE a) 1, .project (vE a) 2]]
        else match findExtGlStructSpec enums ta with
          | some sa =>
            (callArr [.array [vE "_cg_a0", vE "_cg_a1", vE "_cg_a2"]]).map fun body =>
              .letValue (extGlStructPat sa "_cg_a0" "_cg_a1" "_cg_a2") (vE a) body
          | none => none
      | 2, [(a0, .field), (a1, .field), (a2, .field), (b0, .field), (b1, .field), (b2, .field)] =>
        callArr [.array [vE a0, vE a1, vE a2], .array [vE b0, vE b1, vE b2]]
      | 1, [(a0, .field), (a1, .field), (a2, .field)] =>
        callArr [.array [vE a0, vE a1, vE a2]]
      | _, _ => none
  | .blake3 bop =>
    match bop, params with
    | .compress, [(cv, cvTy), (m, mTy), (ctrLo, tLo), (ctrHi, tHi), (blockLen, tLen), (flags, tFl)] =>
      if tLo == TypedRep.u32Ty && tHi == TypedRep.u32Ty &&
         tLen == TypedRep.u32Ty && tFl == TypedRep.u32Ty then
        match findU32StructSpec enums 8 cvTy, findU32StructSpec enums 16 mTy,
              findU32StructSpec enums 8 resultTy with
        | some sCv, some sM, some sOut =>
          some (blake3CompressStructBody sCv sM sOut cv m ctrLo ctrHi blockLen flags)
        | _, _, _ => none
      else if (tLo == .field || tLo == Lower.objTy) &&
              (tHi == .field || tHi == Lower.objTy) &&
              (tLen == .field || tLen == Lower.objTy) &&
              (tFl == .field || tFl == Lower.objTy) then
        match findFieldWordsStructSpec enums 8 cvTy, findFieldWordsStructSpec enums 16 mTy,
              findDigestWordsSpec enums resultTy with
        | some sCv, some sM, some (dOut, outIsObjs) =>
          some (blake3CompressFieldStructBody sCv sM dOut outIsObjs
            cv m ctrLo ctrHi blockLen flags
            (tLo == Lower.objTy) (tHi == Lower.objTy)
            (tLen == Lower.objTy) (tFl == Lower.objTy))
        | _, _, _ => none
      else none
    | .mmcsCompress, [(a, aTy), (b, bTy)] =>
      match findDigestBytesStructSpec enums aTy, findDigestBytesStructSpec enums bTy,
            findDigestBytesStructSpec enums resultTy with
      | some sA, some sB, some sOut => some (blake3MmcsCompressBody sA sB sOut a b)
      | _, _, _ => none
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
        let bsStream? : Option Expr :=
          if bsTy == WitnessIO.byteStreamTy then some (vE bs)
          else byteListToStreamCall? enums objBL bs bsTy
        match bsStream?, findU32StructSpec enums 8 resultTy with
        | some bsStream, some sOut =>
          some (wrapDigest32Result sOut (callE "Blake3::hash" [bsStream]))
        | _, _ =>
          match bsStream?, findDigestWordsSpec enums resultTy with
          | some bsStream, some (dOut, isObjs) =>
            some (wrapFieldDigest32Result dOut isObjs (callE "Blake3::hash" [bsStream]))
          | _, _ =>
            if byteListAsStream && bsTy == WitnessIO.byteStreamTy && resultTy == WitnessIO.byteStreamTy then
              some (callE "IxVMIO::address_to_stream"
                [callE "Blake3::digest_bytes" [callE "Blake3::hash" [vE bs]]])
            else if bsTy == WitnessIO.byteStreamTy && resultTy == blake3DigestTy then
              some (callE "Blake3::hash" [vE bs])
            else none
    | .hashWords, [(bs, bsTy)] =>
      let bsStream? : Option Expr :=
        if bsTy == WitnessIO.byteStreamTy then some (vE bs)
        else byteListToStreamCall? enums objByteList? bs bsTy
      match bsStream?, findDigestWordsSpec enums resultTy with
      | some bsStream, some (dOut, isObjs) =>
        some <|
          letE "_b3_ws"
            (callE "Blake3::pack_digest" [callE "Blake3::hash" [bsStream]])
            (WitnessIO.fields8ToDigestWordsMixedExpr dOut isObjs "_b3_ws")
      | _, _ =>
        if bsTy == WitnessIO.byteStreamTy && resultTy == .array .field 8 then
          some (callE "Blake3::pack_digest" [callE "Blake3::hash" [vE bs]])
        else none
    | .compress, _ | .mmcsCompress, _ | .hash, _ | .hashWords, _ => none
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
          else if keyTy == WitnessIO.byteStreamTy then
            (finishStreamResult enums objByteList? resultTy
              (callE "IxVMIO::read_info"
                [chE, callE "IxVMIO::stream_to_addr32" [vE key]])).map wrap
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
          else if keyTy == WitnessIO.byteStreamTy then
            (wrapScalarResult resultTy
              (callE "IxVMIO::read_tag"
                [chE, callE "IxVMIO::stream_to_addr32" [vE key]])).map wrap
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
    | .ixvmReadChannelWords =>
      match unwrapChannelWordsArgs enums params with
      | some (chE, wordEs, wrap) =>
        let raw := callE "IxVMIO::read_info_words" (chE :: wordEs)
        (finishStreamResult enums objByteList? resultTy raw).map wrap
      | none => none
    | .ixvmReadTagWords =>
      match unwrapChannelWordsArgs enums params with
      | some (chE, wordEs, wrap) =>
        (wrapScalarResult resultTy (callE "IxVMIO::read_tag_words" (chE :: wordEs))).map wrap
      | none => none
    | .ixvmReadAuthClaim =>
      if params.length == 8 then
        match unwrapScalarParams params with
        | some (argEs, wrap) =>
          let raw := callE "IxVMIO::read_claim" argEs
          (finishStreamResult enums objByteList? resultTy (vE "_auth_s")).map fun out =>
            wrap (authStreamExpr raw argEs out)
        | none => none
      else none
    | .ixvmReadAuthChannel =>
      match unwrapChannelWordsArgs enums params with
      | some (chE, wordEs, wrap) =>
        let raw := callE "IxVMIO::read_info_words" (chE :: wordEs)
        (finishStreamResult enums objByteList? resultTy (vE "_auth_s")).map fun out =>
          wrap (authStreamExpr raw wordEs out)
      | none => none
    | .starkReadChannel | .starkReadByteStream | .kzgReadChannel | .kzgSizedChannel =>
      if params.length == wop.arity then
        some (callE wop.qualifiedCall (params.map fun p => vE p.1))
      else none

/-- Local call-site rewriter for bound compression intrinsics.
Only inlines non-ext ops with `canInline = true` directly at call sites;
ext wrappers and `ByteList`/`DigestWords`-adapted `ixvm.io.*`/`blake3.*` wrappers
keep their body rewritten while call sites remain `.call nm`.
When `ambientModulus? = some p`, dropping a leading modulus parameter (`b.dropFirstParam = true`)
is guarded by an explicit `m == p` equality check (failing closed on non-matching or dynamic moduli). -/
def lowerCompressionCall (bindings : List CompressionBinding) (inlineOps : Bool)
    (nm : String) (targs : Option (List Lower.Ty)) (xs xs' : List Expr)
    (ambientModulus? : Option Nat := none) : Expr :=
  if inlineOps && targs == some [] then
    match bindings.find? (·.fnName == nm) with
    | some b =>
      if !b.canInline then .call nm targs xs'
      else
        match b.op with
        | .goldilocks gop =>
          if gop.isExt || gop == .toU64Bytes then .call nm targs xs'
          else (compressionOpExpr b.op xs').getD (.call nm targs xs')
        | .field _ =>
          if !b.dropFirstParam then
            (compressionOpExpr b.op xs').getD (.call nm targs xs')
          else
            match xs, xs' with
            | .literal m :: _, _ :: rest' =>
              match ambientModulus? with
              | some p =>
                if m == p then (compressionOpExpr b.op rest').getD (.call nm targs xs')
                else .call nm targs xs'
              | none =>
                (compressionOpExpr b.op rest').getD (.call nm targs xs')
            | _, _ => .call nm targs xs'
        | _ => (compressionOpExpr b.op xs').getD (.call nm targs xs')
    | none => .call nm targs xs'
  else .call nm targs xs'

mutual

/-- Strictly structural bottom-up compression-intrinsic expression rewriter. -/
def lowerCompressionExpr (bindings : List CompressionBinding) (inlineOps : Bool) (e : Expr)
    (ambientModulus? : Option Nat := none) : Expr :=
  match e with
  | .call nm targs xs =>
    let xs' := lowerCompressionExprList bindings inlineOps xs ambientModulus?
    lowerCompressionCall bindings inlineOps nm targs xs xs' ambientModulus?
  | .tuple xs => .tuple (lowerCompressionExprList bindings inlineOps xs ambientModulus?)
  | .array xs => .array (lowerCompressionExprList bindings inlineOps xs ambientModulus?)
  | .construct ty targs nm xs =>
    .construct ty targs nm (lowerCompressionExprList bindings inlineOps xs ambientModulus?)
  | .constructAs ty targs nm xs =>
    .constructAs ty targs nm (lowerCompressionExprList bindings inlineOps xs ambientModulus?)
  | .record ty fs => .record ty (lowerCompressionExprList bindings inlineOps fs ambientModulus?)
  | .update ty fs => .update ty (lowerCompressionExprList bindings inlineOps fs ambientModulus?)
  | .builtin op xs => .builtin op (lowerCompressionExprList bindings inlineOps xs ambientModulus?)
  | .repeat x n => .repeat (lowerCompressionExpr bindings inlineOps x ambientModulus?) n
  | .index x i => .index (lowerCompressionExpr bindings inlineOps x ambientModulus?) i
  | .slice x a b => .slice (lowerCompressionExpr bindings inlineOps x ambientModulus?) a b
  | .member x f => .member (lowerCompressionExpr bindings inlineOps x ambientModulus?) f
  | .project x i => .project (lowerCompressionExpr bindings inlineOps x ambientModulus?) i
  | .store x => .store (lowerCompressionExpr bindings inlineOps x ambientModulus?)
  | .load x => .load (lowerCompressionExpr bindings inlineOps x ambientModulus?)
  | .hint ty x ch => .hint ty (lowerCompressionExpr bindings inlineOps x ambientModulus?) ch
  | .neg x => .neg (lowerCompressionExpr bindings inlineOps x ambientModulus?)
  | .binary op x y =>
    .binary op (lowerCompressionExpr bindings inlineOps x ambientModulus?)
      (lowerCompressionExpr bindings inlineOps y ambientModulus?)
  | .letValue p x b =>
    .letValue p (lowerCompressionExpr bindings inlineOps x ambientModulus?)
      (lowerCompressionExpr bindings inlineOps b ambientModulus?)
  | .matchValue s arms =>
    .matchValue (lowerCompressionExpr bindings inlineOps s ambientModulus?)
      (lowerCompressionArms bindings inlineOps arms ambientModulus?)
  | .literal n => .literal n
  | .var x => .var x
  | .global nm targs => .global nm targs
  | .control c e => .control c e

def lowerCompressionExprList (bindings : List CompressionBinding) (inlineOps : Bool)
    (xs : List Expr) (ambientModulus? : Option Nat := none) : List Expr :=
  match xs with
  | [] => []
  | x :: xs =>
    lowerCompressionExpr bindings inlineOps x ambientModulus? ::
      lowerCompressionExprList bindings inlineOps xs ambientModulus?

def lowerCompressionArms (bindings : List CompressionBinding) (inlineOps : Bool)
    (arms : List (Pat × Expr)) (ambientModulus? : Option Nat := none) : List (Pat × Expr) :=
  match arms with
  | [] => []
  | (p, b) :: rest =>
    (p, lowerCompressionExpr bindings inlineOps b ambientModulus?) ::
      lowerCompressionArms bindings inlineOps rest ambientModulus?

end

/-- Lower a single `Lower.Fn`: if `f` is bound to an enabled `CompressionOp` with a
matching typed signature, replace its body with the library intrinsic call (marking
`isInline := b.canInline`); otherwise rewrite its body via `lowerCompressionExpr`.
When `ambientModulus? = some _`, refuses to drop a leading modulus parameter
(`b.dropFirstParam = true`) in the function body so callers with non-matching moduli
are never silently miscompiled. -/
def lowerCompressionFn (bindings : List CompressionBinding) (inlineOps : Bool) (f : Fn)
    (enums : List Aiur.Generic.EnumDecl := [])
    (objByteList? : Option WitnessIO.DataByteListDesc := none)
    (byteListAsStream : Bool := false)
    (ambientModulus? : Option Nat := none) : Fn :=
  match bindings.find? (·.fnName == f.name) with
  | some b =>
    if f.typeParams.isEmpty then
      let opParams := if b.dropFirstParam then f.params.drop 1 else f.params
      match (match ambientModulus? with
             | some _ =>
               if b.dropFirstParam then none
               else compressionOpBody b.op opParams f.result enums objByteList? byteListAsStream
             | none =>
               compressionOpBody b.op opParams f.result enums objByteList? byteListAsStream) with
      | some body' => { f with body := body', isInline := b.canInline }
      | none => { f with body := lowerCompressionExpr bindings inlineOps f.body ambientModulus? }
    else
      { f with body := lowerCompressionExpr bindings inlineOps f.body ambientModulus? }
  | none =>
    { f with body := lowerCompressionExpr bindings inlineOps f.body ambientModulus? }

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
        if (fields32ToByteListExpr? enums objBL f.result "_b3_fs").isSome ||
           (findU32StructSpec enums 8 f.result).isSome ||
           (findDigestWordsSpec enums f.result).isSome then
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
          if keyTy == WitnessIO.byteStreamTy then
            streamToByteListAdapters enums objByteList? f.result
          else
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
    | .witness .ixvmReadChannelWords | .witness .ixvmReadAuthChannel =>
      if (unwrapChannelWordsArgs enums opParams).isSome then
        streamToByteListAdapters enums objByteList? f.result
      else []
    | .witness .ixvmReadTagWords => []
    | .witness .ixvmReadAuthClaim =>
      if opParams.length == 8 && (unwrapScalarParams opParams).isSome then
        streamToByteListAdapters enums objByteList? f.result
      else []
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

/-- Core compression-intrinsic lowering pass with explicit `objBL` and `byteListAsStream` flag. -/
def lowerCompressionOpsCoreWith (cfg : CompressionConfig) (fns : List Fn)
    (objBL : Option WitnessIO.DataByteListDesc) (byteListAsStream : Bool) : List Fn :=
  let active := cfg.bindings.filter (fun b => compressionOpEnabled cfg b.op)
  if active.isEmpty then fns
  else
    let adapters := demandedAdapterFns cfg.enums active fns objBL
    fns.map (fun f => lowerCompressionFn active cfg.inlineOps f cfg.enums objBL byteListAsStream) ++
      adapters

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

/-- Modulus-guarded `lowerCompressionOpsCoreWith`: enforces `m == ambientModulus` at
`dropFirstParam = true` call sites and refuses to drop parameter 0 in function bodies. -/
def lowerCompressionOpsCoreWithForModulus (ambientModulus : Nat) (cfg : CompressionConfig)
    (fns : List Fn) (objBL : Option WitnessIO.DataByteListDesc) (byteListAsStream : Bool) : List Fn :=
  let active := cfg.bindings.filter (fun b => compressionOpEnabled cfg b.op)
  if active.isEmpty then fns
  else
    let adapters := demandedAdapterFns cfg.enums active fns objBL
    fns.map (fun f => lowerCompressionFn active cfg.inlineOps f cfg.enums objBL byteListAsStream
      (some ambientModulus)) ++ adapters

/-- Modulus-guarded `lowerCompressionOpsCore`. -/
def lowerCompressionOpsCoreForModulus (ambientModulus : Nat) (cfg : CompressionConfig)
    (fns : List Fn) : List Fn :=
  let active := cfg.bindings.filter (fun b => compressionOpEnabled cfg b.op)
  if active.isEmpty then fns
  else
    let objBL := inferObjByteListDesc? cfg.enums fns (active.map fun b => (b.fnName, b.op))
    let adapters := demandedAdapterFns cfg.enums active fns objBL
    fns.map (fun f => lowerCompressionFn active cfg.inlineOps f cfg.enums objBL false
      (some ambientModulus)) ++ adapters

/-- Modulus-guarded `lowerCompressionOps`. -/
def lowerCompressionOpsForModulus (ambientModulus : Nat) (cfg : CompressionConfig)
    (fns : List Fn) : List Fn :=
  let lowered := lowerCompressionOpsCoreForModulus ambientModulus cfg fns
  match cfg.pruneRoots with
  | some roots => pruneUnreachable roots lowered
  | none => lowered

/-! ### Zero-Copy `ByteList` → `Bytes::Stream` Representation Pass (`rewriteByteListProgram`)

Eliminates redundant `Bytes::Stream` ↔ `Prog::D<id>` (`ByteList`) copies by rewriting a pure
monomorphic byte-list enum (`Nil | Cons(Field, &D<id>)`) directly to `Bytes::Stream`
(`&Lists::Node<UInt8::U8>`) across all internal functions and data structures, using inline
`IxVMIO::stream_{nil,cons,step}` helpers with single-load `stepped` fusion and zero-allocation
tail `loadMap` unboxing. -/

/-- Reserved variable prefix for fresh `IxVMIO::stream_step` locals. -/
def zbsPrefix : String := "_zbs_"

def isZbsName (s : String) : Bool :=
  s.toList.take 5 == ['_', 'z', 'b', 's', '_']

def isProgQualified (s : String) : Bool :=
  s.toList.take 6 == ['P', 'r', 'o', 'g', ':', ':']

def zbsHasVar (n : Nat) : String := "_zbs_h_" ++ Lower.localName n
def zbsByteVar (n : Nat) : String := "_zbs_b_" ++ Lower.localName n
def zbsRestVar (n : Nat) : String := "_zbs_r_" ++ Lower.localName n

mutual

def tyMentionsEnum (enumName : String) : Lower.Ty → Bool
  | .named nm args => nm == enumName || tyListMentionsEnum enumName args
  | .tuple ts => tyListMentionsEnum enumName ts
  | .array t _ | .ptr t => tyMentionsEnum enumName t
  | .field | .param _ => false

def tyListMentionsEnum (enumName : String) : List Lower.Ty → Bool
  | [] => false
  | t :: ts => tyMentionsEnum enumName t || tyListMentionsEnum enumName ts

end

mutual

def tyHasByteStream : Lower.Ty → Bool
  | .named nm args =>
    nm == "Bytes::Stream" ||
    (nm == "Lists::Node" && args == [.named "UInt8::U8" []]) ||
    tyListHasByteStream args
  | .tuple ts => tyListHasByteStream ts
  | .array t _ | .ptr t => tyHasByteStream t
  | .field | .param _ => false

def tyListHasByteStream : List Lower.Ty → Bool
  | [] => false
  | t :: ts => tyHasByteStream t || tyListHasByteStream ts

end

mutual

/-- Replace every occurrence of `.named enumName []` with `WitnessIO.byteStreamTy`. -/
def rewriteByteListTy (enumName : String) : Lower.Ty → Lower.Ty
  | .named nm [] =>
    if nm == enumName then WitnessIO.byteStreamTy else .named nm []
  | .named nm args =>
    .named nm (rewriteByteListTyList enumName args)
  | .tuple ts => .tuple (rewriteByteListTyList enumName ts)
  | .array t n => .array (rewriteByteListTy enumName t) n
  | .ptr t => .ptr (rewriteByteListTy enumName t)
  | .field => .field
  | .param p => .param p

def rewriteByteListTyList (enumName : String) : List Lower.Ty → List Lower.Ty
  | [] => []
  | t :: ts => rewriteByteListTy enumName t :: rewriteByteListTyList enumName ts

end

mutual

def patMentionsEnum (enumName : String) : Pat → Bool
  | .literal _ | .wildcard | .bind _ => false
  | .global _ t? => match t? with | some t => tyMentionsEnum enumName t | none => false
  | .tuple ps | .array ps => patListMentionsEnum enumName ps
  | .repeat p _ | .load p => patMentionsEnum enumName p
  | .orElse l r _ => patMentionsEnum enumName l || patMentionsEnum enumName r
  | .record h ps => tyMentionsEnum enumName h.type || patListMentionsEnum enumName ps
  | .construct t _ ps | .constructAs _ t _ ps =>
    tyMentionsEnum enumName t || patListMentionsEnum enumName ps

def patListMentionsEnum (enumName : String) : List Pat → Bool
  | [] => false
  | p :: ps => patMentionsEnum enumName p || patListMentionsEnum enumName ps

end

def patHasZbsBinder (p : Pat) : Bool :=
  p.bindingNames.any isZbsName

def isSimpleByteListPat : Pat → Bool
  | .wildcard => true
  | .bind x => !isZbsName x
  | _ => false

def isNilArmPat (d : WitnessIO.DataByteListDesc) : Pat → Bool
  | .construct (.named nm []) ctor [] => nm == d.enumName && ctor == d.nilCtor
  | .wildcard => true
  | _ => false

def matchConsArmPat (d : WitnessIO.DataByteListDesc) : Pat → Option (Pat × Pat)
  | .construct (.named nm []) ctor [p0, p1] =>
    if nm == d.enumName && ctor == d.consCtor then some (p0, p1) else none
  | .wildcard => some (.wildcard, .wildcard)
  | _ => none

def firstNilArm (d : WitnessIO.DataByteListDesc) : List (Pat × Expr) → Option Expr
  | [] => none
  | (p, b) :: rest => if isNilArmPat d p then some b else firstNilArm d rest

def firstConsArm (d : WitnessIO.DataByteListDesc) :
    List (Pat × Expr) → Option (Pat × Pat × Expr)
  | [] => none
  | (p, b) :: rest =>
    match matchConsArmPat d p with
    | some (p0, p1) => some (p0, p1, b)
    | none => firstConsArm d rest

theorem sizeOf_firstNilArm_lt {d : WitnessIO.DataByteListDesc} :
    ∀ {arms : List (Pat × Expr)} {e : Expr},
      firstNilArm d arms = some e → sizeOf e < sizeOf arms
  | [], _, h => by simp [firstNilArm] at h
  | (p, b) :: rest, e, h => by
    unfold firstNilArm at h
    split at h
    · injection h with h; subst h; simp_wf; omega
    · have := sizeOf_firstNilArm_lt h; simp_wf; omega

theorem sizeOf_firstConsArm_lt {d : WitnessIO.DataByteListDesc} :
    ∀ {arms : List (Pat × Expr)} {p0 p1 : Pat} {e : Expr},
      firstConsArm d arms = some (p0, p1, e) → sizeOf e < sizeOf arms
  | [], _, _, _, h => by simp [firstConsArm] at h
  | (p, b) :: rest, p0, p1, e, h => by
    unfold firstConsArm at h
    cases hm : matchConsArmPat d p with
    | some pp =>
      rw [hm] at h; rcases pp with ⟨q0, q1⟩
      injection h with h; injection h with _ h; injection h with _ h
      subst h; simp_wf; omega
    | none =>
      rw [hm] at h
      have := sizeOf_firstConsArm_lt h; simp_wf; omega

def isValidByteListArmPat (d : WitnessIO.DataByteListDesc) : Pat → Bool
  | .construct (.named nm []) ctor [] => nm == d.enumName && ctor == d.nilCtor
  | .construct (.named nm []) ctor [p0, p1] =>
    nm == d.enumName && ctor == d.consCtor &&
    isSimpleByteListPat p0 && isSimpleByteListPat p1 &&
    match p0, p1 with
    | .bind x, .bind y => x != y
    | _, _ => true
  | .wildcard => true
  | _ => false

def armsMatchByteList (d : WitnessIO.DataByteListDesc) (arms : List (Pat × Expr)) : Bool :=
  arms.any fun a => patMentionsEnum d.enumName a.1

mutual

private def isHintSafeTyStep (enums : List Aiur.Generic.EnumDecl)
    (d : WitnessIO.DataByteListDesc) (recEnum : Lower.Ty → Bool) : Lower.Ty → Bool
  | .field => true
  | .tuple ts => isHintSafeTyStepList enums d recEnum ts
  | .array t _ => isHintSafeTyStep enums d recEnum t
  | .named nm [] =>
    if nm == d.enumName || nm == Lower.qualified d.enumName ||
       nm.toList.contains '$' || nm == "Bytes::Stream" then false
    else
      match enums.find? (·.name == nm) with
      | none => true
      | some ed =>
        ed.constructors.all fun c => c.fields.all recEnum
  | .ptr _ | .param _ | .named _ (_ :: _) => false

private def isHintSafeTyStepList (enums : List Aiur.Generic.EnumDecl)
    (d : WitnessIO.DataByteListDesc) (recEnum : Lower.Ty → Bool) : List Lower.Ty → Bool
  | [] => true
  | t :: ts => isHintSafeTyStep enums d recEnum t && isHintSafeTyStepList enums d recEnum ts

end

/-- Fuel-bounded transitive check that `t` is pointer-free, monomorphic, non-`ByteList`,
non-`Bytes::Stream`, and does not transitively contain `d.enumName` (or pointers/`Bytes::Stream`)
through any enum declaration in `enums` (failing closed when `fuel` runs out on cyclic enums). -/
def isHintSafeTyFuel (enums : List Aiur.Generic.EnumDecl)
    (d : WitnessIO.DataByteListDesc) : Nat → Lower.Ty → Bool
  | 0, _ => false
  | fuel + 1, t => isHintSafeTyStep enums d (isHintSafeTyFuel enums d fuel) t

/-- Transitive `.hint` type safety check against the program's enum table `enums`:
rejects `d.enumName`, pointers, `Bytes::Stream`, cyclic enums, and any enum whose
constructors directly or transitively contain `d.enumName`. -/
def isHintSafeTyTransitive (enums : List Aiur.Generic.EnumDecl)
    (d : WitnessIO.DataByteListDesc) (t : Lower.Ty) : Bool :=
  isHintSafeTyFuel enums d (enums.length + 1) t

mutual

/-- True iff `t` is a pointer-free, monomorphic, non-`ByteList`, non-`Bytes::Stream` type
safe as a `.hint` result type during zero-copy `ByteList` elimination (covers `.field`,
tuples/arrays, and flat unboxed `GuessLower` enum result types such as `QuotRem`/`Option`).
When an enum declaration table `enums` is passed, transitively rejects enums containing
`d.enumName` via `isHintSafeTyTransitive`. -/
def isHintSafeTy (d : WitnessIO.DataByteListDesc) (t : Lower.Ty)
    (enums : List Aiur.Generic.EnumDecl := []) : Bool :=
  if enums.isEmpty then
    match t with
    | .field => true
    | .tuple ts => isHintSafeTyList d ts
    | .array t _ => isHintSafeTy d t
    | .named nm [] =>
      nm != d.enumName && nm != Lower.qualified d.enumName &&
      !nm.toList.contains '$' && nm != "Bytes::Stream"
    | .ptr _ | .param _ | .named _ (_ :: _) => false
  else
    isHintSafeTyTransitive enums d t

def isHintSafeTyList (d : WitnessIO.DataByteListDesc) (ts : List Lower.Ty)
    (enums : List Aiur.Generic.EnumDecl := []) : Bool :=
  match ts with
  | [] => true
  | t :: ts => isHintSafeTy d t enums && isHintSafeTyList d ts enums

end

mutual

/-- Simple pattern allowed in `letValue` and non-`ByteList` `matchValue` arms during
zero-copy `ByteList` elimination (no `d.enumName`, no `_zbs_` binders, no exotic loads/records). -/
def patSafeForByteListElim (d : WitnessIO.DataByteListDesc) : Pat → Bool
  | .literal _ | .wildcard => true
  | .bind x => !isZbsName x
  | .tuple ps | .array ps => patListSafeForByteListElim d ps
  | .construct (.named nm []) _ ps =>
    nm != d.enumName && nm != Lower.qualified d.enumName &&
    !nm.toList.contains '$' && patListSafeForByteListElim d ps
  | _ => false

def patListSafeForByteListElim (d : WitnessIO.DataByteListDesc) : List Pat → Bool
  | [] => true
  | p :: ps => patSafeForByteListElim d p && patListSafeForByteListElim d ps

end

mutual

/-- Fail-closed syntactic safety check guaranteeing `rewriteByteListExpr` handles every
occurrence of `d` cleanly and preserves backward soundness. -/
def exprSafeForByteListElim (d : WitnessIO.DataByteListDesc) : Expr → Bool
  | .literal _ => true
  | .var x => !isZbsName x
  | .global _ _ | .control _ _ | .constructAs _ _ _ _ | .record _ _
  | .member _ _ | .update _ _ | .repeat _ _ | .slice _ _ _ => false
  | .tuple xs | .array xs | .builtin _ xs =>
    exprListSafeForByteListElim d xs
  | .construct nm targs ctor xs =>
    if nm == d.enumName then
      targs == some [] &&
      ((ctor == d.nilCtor && xs.isEmpty) || (ctor == d.consCtor && xs.length == 2)) &&
      exprListSafeForByteListElim d xs
    else
      targs == some [] && nm != Lower.qualified d.enumName && !nm.toList.contains '$' &&
      exprListSafeForByteListElim d xs
  | .call _ targs xs =>
    targs == some [] && exprListSafeForByteListElim d xs
  | .index x _ | .project x _ | .store x | .load x | .neg x =>
    exprSafeForByteListElim d x
  | .hint t k _ =>
    isHintSafeTy d t && exprSafeForByteListElim d k
  | .binary _ l r =>
    exprSafeForByteListElim d l && exprSafeForByteListElim d r
  | .letValue p val body =>
    patSafeForByteListElim d p &&
    exprSafeForByteListElim d val && exprSafeForByteListElim d body
  | .matchValue scrut arms =>
    exprSafeForByteListElim d scrut &&
    (if armsMatchByteList d arms then
       arms.all (fun a => isValidByteListArmPat d a.1) &&
       ((firstNilArm d arms).isSome || (firstConsArm d arms).isSome)
     else
       arms.all (fun a => patSafeForByteListElim d a.1)) &&
    armsSafeForByteListElim d arms

def exprListSafeForByteListElim (d : WitnessIO.DataByteListDesc) : List Expr → Bool
  | [] => true
  | x :: xs => exprSafeForByteListElim d x && exprListSafeForByteListElim d xs

def armsSafeForByteListElim (d : WitnessIO.DataByteListDesc) : List (Pat × Expr) → Bool
  | [] => true
  | (_, b) :: rest => exprSafeForByteListElim d b && armsSafeForByteListElim d rest

end

mutual

/-- Verify that every `.hint t k _` inside `e` satisfies transitive enum safety
`isHintSafeTyTransitive enums d t` (rejecting enums that directly or transitively wrap `d`). -/
def exprHintsSafeTransitive (enums : List Aiur.Generic.EnumDecl)
    (d : WitnessIO.DataByteListDesc) : Expr → Bool
  | .hint t k _ => isHintSafeTyTransitive enums d t && exprHintsSafeTransitive enums d k
  | .literal _ | .var _ | .global _ _ => true
  | .control _ e | .repeat e _ | .index e _ | .slice e _ _ | .member e _
  | .project e _ | .store e | .load e | .neg e => exprHintsSafeTransitive enums d e
  | .binary _ l r | .letValue _ l r =>
    exprHintsSafeTransitive enums d l && exprHintsSafeTransitive enums d r
  | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
  | .record _ xs | .update _ xs | .builtin _ xs | .call _ _ xs =>
    exprListHintsSafeTransitive enums d xs
  | .matchValue s arms =>
    exprHintsSafeTransitive enums d s && armsHintsSafeTransitive enums d arms

def exprListHintsSafeTransitive (enums : List Aiur.Generic.EnumDecl)
    (d : WitnessIO.DataByteListDesc) : List Expr → Bool
  | [] => true
  | x :: xs => exprHintsSafeTransitive enums d x && exprListHintsSafeTransitive enums d xs

def armsHintsSafeTransitive (enums : List Aiur.Generic.EnumDecl)
    (d : WitnessIO.DataByteListDesc) : List (Pat × Expr) → Bool
  | [] => true
  | (_, b) :: rest => exprHintsSafeTransitive enums d b && armsHintsSafeTransitive enums d rest

end

/-- Strengthened `exprSafeForByteListElim` that also transitively checks all `.hint` types
against `enums` via `isHintSafeTyTransitive`. -/
def exprSafeForByteListElimTransitive (enums : List Aiur.Generic.EnumDecl)
    (d : WitnessIO.DataByteListDesc) (e : Expr) : Bool :=
  exprSafeForByteListElim d e && exprHintsSafeTransitive enums d e

/-- Coarse abstract type used by `canElimByteList` to certify that `ByteList` (`d.enumName`)
is never dereferenced by `.load` or compared by `.ptrEq`, and that every `D::Cons` tail has
exact `ByteList` or `&ByteList` type. -/
inductive ByteListAbsTy where
  | pf
  | tuple (ts : List ByteListAbsTy)
  | ptr (t : ByteListAbsTy)
  | enum (nm : String)
  deriving Repr, Inhabited

mutual

def ByteListAbsTy.beq : ByteListAbsTy → ByteListAbsTy → Bool
  | .pf, .pf => true
  | .tuple xs, .tuple ys => ByteListAbsTy.beqList xs ys
  | .ptr x, .ptr y => ByteListAbsTy.beq x y
  | .enum a, .enum b => a == b
  | _, _ => false

def ByteListAbsTy.beqList : List ByteListAbsTy → List ByteListAbsTy → Bool
  | [], [] => true
  | x :: xs, y :: ys => ByteListAbsTy.beq x y && ByteListAbsTy.beqList xs ys
  | _, _ => false

end

instance : BEq ByteListAbsTy := ⟨ByteListAbsTy.beq⟩

mutual

private theorem ByteListAbsTy.beq_iff_eq : ∀ (a b : ByteListAbsTy), a.beq b = true ↔ a = b
  | .pf, .pf => by simp [ByteListAbsTy.beq]
  | .tuple xs, .tuple ys => by
    simp only [ByteListAbsTy.beq, ByteListAbsTy.tuple.injEq]
    exact ByteListAbsTy.beqList_iff_eq xs ys
  | .ptr x, .ptr y => by
    simp only [ByteListAbsTy.beq, ByteListAbsTy.ptr.injEq]
    exact ByteListAbsTy.beq_iff_eq x y
  | .enum a, .enum b => by simp [ByteListAbsTy.beq]
  | .pf, .tuple _ | .pf, .ptr _ | .pf, .enum _
  | .tuple _, .pf | .tuple _, .ptr _ | .tuple _, .enum _
  | .ptr _, .pf | .ptr _, .tuple _ | .ptr _, .enum _
  | .enum _, .pf | .enum _, .tuple _ | .enum _, .ptr _ => by simp [ByteListAbsTy.beq]

private theorem ByteListAbsTy.beqList_iff_eq :
    ∀ (xs ys : List ByteListAbsTy), ByteListAbsTy.beqList xs ys = true ↔ xs = ys
  | [], [] => by simp [ByteListAbsTy.beqList]
  | x :: xs, y :: ys => by
    simp only [ByteListAbsTy.beqList, Bool.and_eq_true, List.cons.injEq]
    exact and_congr (ByteListAbsTy.beq_iff_eq x y) (ByteListAbsTy.beqList_iff_eq xs ys)
  | [], _ :: _ | _ :: _, [] => by simp [ByteListAbsTy.beqList]

end

instance : LawfulBEq ByteListAbsTy where
  eq_of_beq h := (ByteListAbsTy.beq_iff_eq _ _).mp h
  rfl := (ByteListAbsTy.beq_iff_eq _ _).mpr rfl

def namesNodup : List String → Bool
  | [] => true
  | x :: rest => !rest.contains x && namesNodup rest

mutual

def absTyOfLower (enums : List Aiur.Generic.EnumDecl) : Lower.Ty → ByteListAbsTy
  | .field | .param _ => .pf
  | .ptr t => .ptr (absTyOfLower enums t)
  | .named nm [] =>
    if enums.any (·.name == nm) then .enum nm else .pf
  | .named _ (_ :: _) => .pf
  | .tuple ts =>
    let ats := absTyOfLowerList enums ts
    if ats.all (· == .pf) then .pf else .tuple ats
  | .array t n =>
    let aty := absTyOfLower enums t
    if aty == .pf then .pf else .tuple (List.replicate n aty)

def absTyOfLowerList (enums : List Aiur.Generic.EnumDecl) :
    List Lower.Ty → List ByteListAbsTy
  | [] => []
  | t :: ts => absTyOfLower enums t :: absTyOfLowerList enums ts

end

def findEnumCtorFields (enums : List Aiur.Generic.EnumDecl) (en ctor : String) :
    Option (List Lower.Ty) :=
  match enums.find? (·.name == en) with
  | some ed =>
    match ed.constructors.find? (·.name == ctor) with
    | some c => some c.fields
    | none => none
  | none => none

mutual

def bindPatAbsTy? (enums : List Aiur.Generic.EnumDecl) :
    Pat → ByteListAbsTy → List (String × ByteListAbsTy) →
      Option (List (String × ByteListAbsTy))
  | .wildcard, _, env => some env
  | .literal _, .pf, env => some env
  | .literal _, _, _ => none
  | .bind x, tv, env => some ((x, tv) :: env)
  | .tuple ps, .pf, env | .array ps, .pf, env =>
    bindPatListUniformAbsTy? enums ps .pf env
  | .tuple ps, .tuple ts, env | .array ps, .tuple ts, env =>
    if ps.length == ts.length then bindPatListAbsTy? enums ps ts env else none
  | .construct (.named en []) ctor ps, .enum en', env =>
    if en == en' then
      match findEnumCtorFields enums en ctor with
      | some fields =>
        let ts := absTyOfLowerList enums fields
        if ps.length == ts.length then bindPatListAbsTy? enums ps ts env else none
      | none => none
    else none
  | .construct (.named en []) _ ps, .pf, env =>
    if (enums.find? (·.name == en)).isNone then
      bindPatListUniformAbsTy? enums ps .pf env
    else none
  | _, _, _ => none

def bindPatListUniformAbsTy? (enums : List Aiur.Generic.EnumDecl) :
    List Pat → ByteListAbsTy → List (String × ByteListAbsTy) →
      Option (List (String × ByteListAbsTy))
  | [], _, env => some env
  | p :: ps, t, env =>
    match bindPatListUniformAbsTy? enums ps t env with
    | some env1 => bindPatAbsTy? enums p t env1
    | none => none

def bindPatListAbsTy? (enums : List Aiur.Generic.EnumDecl) :
    List Pat → List ByteListAbsTy → List (String × ByteListAbsTy) →
      Option (List (String × ByteListAbsTy))
  | [], [], env => some env
  | p :: ps, t :: ts, env =>
    match bindPatListAbsTy? enums ps ts env with
    | some env1 => bindPatAbsTy? enums p t env1
    | none => none
  | _, _, _ => none

end

mutual

def inferAbsTy? (prog : Aiur.Generic.Program Nat) (d : WitnessIO.DataByteListDesc)
    (env : List (String × ByteListAbsTy)) : Expr → Option ByteListAbsTy
  | .literal _ => some .pf
  | .var x => env.lookup x
  | .tuple xs | .array xs =>
    match inferAbsTyList? prog d env xs with
    | some ts => some (if ts.all (· == .pf) then .pf else .tuple ts)
    | none => none
  | .index x i | .project x i =>
    match inferAbsTy? prog d env x with
    | some .pf => some .pf
    | some (.tuple ts) => ts[i]?
    | _ => none
  | .store x =>
    match inferAbsTy? prog d env x with
    | some t => some (.ptr t)
    | none => none
  | .load x =>
    match inferAbsTy? prog d env x with
    | some (.ptr t) => some t
    | _ => none
  | .neg x =>
    if inferAbsTy? prog d env x == some .pf then some .pf else none
  | .binary _ l r =>
    if inferAbsTy? prog d env l == some .pf && inferAbsTy? prog d env r == some .pf then
      some .pf
    else none
  | .builtin op xs =>
    match inferAbsTyList? prog d env xs with
    | none => none
    | some ts =>
      match op, ts with
      | .ascribe _, [t] => some t
      | .debug _, _ => some .pf
      | .assertEq _, [_, _] => some .pf
      | .ptrEq, [.ptr _, .ptr _] => some .pf
      | _, _ => none
  | .hint t k _ =>
    if isHintSafeTy d t && (inferAbsTy? prog d env k).isSome then
      some (absTyOfLower prog.enums t)
    else none
  | .construct nm targs ctor xs =>
    if targs != some [] then none
    else
      match inferAbsTyList? prog d env xs with
      | none => none
      | some ts =>
        match findEnumCtorFields prog.enums nm ctor with
        | some fields =>
          if ts == absTyOfLowerList prog.enums fields then some (.enum nm) else none
        | none =>
          if (prog.enums.find? (·.name == nm)).isNone &&
              Lower.hasDoubleColon nm.toList && !isProgQualified nm &&
              ts.all (· == .pf) then
            some .pf
          else none
  | .call nm targs xs =>
    if targs != some [] then none
    else
      match inferAbsTyList? prog d env xs with
      | none => none
      | some ts =>
        match prog.functions.find? (·.name == nm) with
        | some fnDecl =>
          if ts == absTyOfLowerList prog.enums (fnDecl.params.map Prod.snd) then
            some (absTyOfLower prog.enums fnDecl.result)
          else none
        | none =>
          if Lower.hasDoubleColon nm.toList && !isProgQualified nm &&
              ts.all (· == .pf) then
            some .pf
          else none
  | .letValue p val body =>
    match inferAbsTy? prog d env val with
    | some tv =>
      match bindPatAbsTy? prog.enums p tv env with
      | some env' => inferAbsTy? prog d env' body
      | none => none
    | none => none
  | .matchValue scrut arms =>
    match inferAbsTy? prog d env scrut with
    | some ts => inferArmsAbsTy? prog d env ts arms
    | none => none
  | .global _ _ | .control _ _ | .constructAs _ _ _ _ | .record _ _
  | .member _ _ | .update _ _ | .repeat _ _ | .slice _ _ _ => none

def inferAbsTyList? (prog : Aiur.Generic.Program Nat) (d : WitnessIO.DataByteListDesc)
    (env : List (String × ByteListAbsTy)) : List Expr → Option (List ByteListAbsTy)
  | [] => some []
  | x :: xs =>
    match inferAbsTy? prog d env x, inferAbsTyList? prog d env xs with
    | some t, some ts => some (t :: ts)
    | _, _ => none

def inferArmsAbsTy? (prog : Aiur.Generic.Program Nat) (d : WitnessIO.DataByteListDesc)
    (env : List (String × ByteListAbsTy)) (scrutTy : ByteListAbsTy) :
    List (Pat × Expr) → Option ByteListAbsTy
  | [] => none
  | (p, b) :: rest =>
    match bindPatAbsTy? prog.enums p scrutTy env with
    | none => none
    | some env' =>
      match inferAbsTy? prog d env' b with
      | none => none
      | some t1 =>
        match rest with
        | [] => some t1
        | _ :: _ =>
          match inferArmsAbsTy? prog d env scrutTy rest with
          | some t2 => if t1 == t2 then some t1 else none
          | none => none

end

/-- True iff `prog` already references `Bytes::Stream` / `Lists::Node<UInt8::U8>` in any
declaration signature. -/
def progUsesByteStream (prog : Aiur.Generic.Program Nat) : Bool :=
  prog.enums.any (fun ed => ed.constructors.any fun c => tyListHasByteStream c.fields) ||
  prog.functions.any fun f =>
    tyHasByteStream f.result || f.params.any fun p => tyHasByteStream p.2

/-- Fail-closed eligibility check for replacing pure byte-list enum `d` with `Bytes::Stream`
across `prog` while preserving export ABIs and backward soundness. -/
def canElimByteList (d : WitnessIO.DataByteListDesc) (prog : Aiur.Generic.Program Nat) : Bool :=
  findDataByteListDesc prog.enums (.named d.enumName []) == some d &&
  !Lower.hasDoubleColon d.enumName.toList &&
  d.nilCtor != d.consCtor &&
  !progUsesByteStream prog &&
  prog.structs.isEmpty &&
  prog.consts.isEmpty &&
  prog.aliases.isEmpty &&
  namesNodup (prog.enums.map (·.name)) &&
  prog.enums.all (fun ed =>
    !Lower.hasDoubleColon ed.name.toList && !ed.name.toList.contains '$' &&
    namesNodup (ed.constructors.map (·.name))) &&
  (namesNodup (prog.functions.map (·.name)) &&
    prog.functions.all (fun f => exprSafeForByteListElimTransitive prog.enums d f.body)) &&
  prog.functions.all fun f =>
    !Lower.hasDoubleColon f.name.toList &&
    f.typeParams.isEmpty &&
    namesNodup (f.params.map Prod.fst) &&
    f.params.all (fun p => !isZbsName p.1) &&
    (!f.name.startsWith "main" ||
      (!tyMentionsEnum d.enumName f.result &&
       f.params.all fun p => !tyMentionsEnum d.enumName p.2)) &&
    exprSafeForByteListElim d f.body &&
    inferAbsTy? prog d (f.params.map fun (nm, ty) => (nm, absTyOfLower prog.enums ty)) f.body ==
      some (absTyOfLower prog.enums f.result)

mutual

/-- True iff every free occurrence of `v` in `e` appears exclusively inside `.load (.var v)`. -/
def varOnlyLoadedIn (v : String) : Expr → Bool
  | .var x => x != v
  | .load (.var _) => true
  | .load e => varOnlyLoadedIn v e
  | .store e | .neg e | .repeat e _ | .index e _ | .slice e _ _
  | .member e _ | .project e _ | .hint _ e _ | .control _ e => varOnlyLoadedIn v e
  | .binary _ l r => varOnlyLoadedIn v l && varOnlyLoadedIn v r
  | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
  | .record _ xs | .update _ xs | .builtin _ xs | .call _ _ xs =>
    varOnlyLoadedInList v xs
  | .letValue p val body =>
    varOnlyLoadedIn v val && (p.bindingNames.contains v || varOnlyLoadedIn v body)
  | .matchValue scrut arms =>
    varOnlyLoadedIn v scrut && varOnlyLoadedInArms v arms
  | .literal _ | .global _ _ => true

def varOnlyLoadedInList (v : String) : List Expr → Bool
  | [] => true
  | x :: xs => varOnlyLoadedIn v x && varOnlyLoadedInList v xs

def varOnlyLoadedInArms (v : String) : List (Pat × Expr) → Bool
  | [] => true
  | (p, b) :: rest =>
    (p.bindingNames.contains v || varOnlyLoadedIn v b) && varOnlyLoadedInArms v rest

end

def dropBoundStepped (bound : List String)
    (stepped : List (String × String × String)) : List (String × String × String) :=
  stepped.filter fun p => !bound.contains p.1

def dropBoundLoadMap (bound : List String)
    (loadMap : List (String × String)) : List (String × String) :=
  loadMap.filter fun p => !bound.contains p.1

/-- Wrap a rewritten `Cons(p0, p1)` arm body with bindings from `(bNm, rNm)`, collapsing
direct `proj 0` (`match s { Cons(q, _) => q }`) straight to `bNm` and avoiding `.store`
whenever `p1` was unboxed through `loadMap` (`useLoadMap = true`). -/
def wrapConsPat (p0 p1 : Pat) (useLoadMap : Bool) (bNm rNm : String) (body' : Expr) : Expr :=
  let body1 :=
    match p1 with
    | .bind q1 => if useLoadMap then body' else letE q1 (.store (vE rNm)) body'
    | _ => body'
  match p0 with
  | .bind q0 =>
    match body1 with
    | .var x => if x == q0 then vE bNm else letE q0 (vE bNm) body1
    | _ => letE q0 (vE bNm) body1
  | _ => body1

/-- Look up a scrutinee expression in the `stepped` fusion map when it is a variable. -/
def lookupSteppedScrut (stepped : List (String × String × String)) : Expr → Option (String × String)
  | .var sVar => stepped.lookup sVar
  | _ => none

mutual

/-- Single-pass zero-copy `ByteList` → `Bytes::Stream` expression rewriter with
single-load `stepped` fusion and zero-allocation tail `loadMap` unboxing. -/
def rewriteByteListExpr (d : WitnessIO.DataByteListDesc)
    (stepped : List (String × String × String))
    (loadMap : List (String × String)) (c : Nat) : Expr → Expr × Nat
  | .load (.var x) =>
    match loadMap.lookup x with
    | some rNm => (vE rNm, c)
    | none => (.load (.var x), c)
  | .load e =>
    let (e', c1) := rewriteByteListExpr d stepped loadMap c e
    (.load e', c1)
  | .construct nm targs ctor xs =>
    if nm == d.enumName && targs == some [] then
      if ctor == d.nilCtor && xs.isEmpty then
        (callE "IxVMIO::stream_nil" [], c)
      else if ctor == d.consCtor then
        match xs with
        | [eB, .store eTail] =>
          let (eB', c1) := rewriteByteListExpr d stepped loadMap c eB
          let (eTail', c2) := rewriteByteListExpr d stepped loadMap c1 eTail
          (callE "IxVMIO::stream_cons" [eB', eTail'], c2)
        | [eB, eTailPtr] =>
          let (eB', c1) := rewriteByteListExpr d stepped loadMap c eB
          let (eTailPtr', c2) := rewriteByteListExpr d stepped loadMap c1 eTailPtr
          (callE "IxVMIO::stream_cons" [eB', .load eTailPtr'], c2)
        | xs' =>
          let (xsOut, c1) := rewriteByteListExprList d stepped loadMap c xs'
          (.construct nm targs ctor xsOut, c1)
      else
        let (xs', c1) := rewriteByteListExprList d stepped loadMap c xs
        (.construct nm targs ctor xs', c1)
    else
      let (xs', c1) := rewriteByteListExprList d stepped loadMap c xs
      (.construct nm targs ctor xs', c1)
  | .matchValue scrut arms =>
    if armsMatchByteList d arms then
      match _hNil : firstNilArm d arms, hCons : firstConsArm d arms with
      | some eNil, some (p0, p1, eCons) =>
        let (scrut', c1) := rewriteByteListExpr d stepped loadMap c scrut
        let hNm := zbsHasVar c1
        let bNm := zbsByteVar c1
        let rNm := zbsRestVar c1
        let c2 := c1 + 1
        let (eNil', c3) := rewriteByteListExpr d stepped loadMap c2 eNil
        let steppedCons :=
          match scrut with
          | .var sVar =>
            if (loadMap.lookup sVar).isNone then (sVar, bNm, rNm) :: stepped else stepped
          | _ => stepped
        let bound := p0.bindingNames ++ p1.bindingNames
        let stepped1 := dropBoundStepped bound steppedCons
        let loadMap0 := dropBoundLoadMap bound loadMap
        let useLM := match p1 with | .bind q1 => varOnlyLoadedIn q1 eCons | _ => false
        let loadMap1 := match p1 with
          | .bind q1 => if useLM then (q1, rNm) :: loadMap0 else loadMap0
          | _ => loadMap0
        let (body', c4) := rewriteByteListExpr d stepped1 loadMap1 c3 eCons
        let eCons' := wrapConsPat p0 p1 useLM bNm rNm body'
        (.letValue (.tuple [.bind hNm, .bind bNm, .bind rNm])
          (callE "IxVMIO::stream_step" [scrut'])
          (Lower.matchE (vE hNm) [(.literal 0, eNil'), (.wildcard, eCons')]), c4)
      | none, some (p0, p1, eCons) =>
        match lookupSteppedScrut stepped scrut with
        | some (bNm, rNm) =>
          let bound := p0.bindingNames ++ p1.bindingNames
          let stepped1 := dropBoundStepped bound stepped
          let loadMap0 := dropBoundLoadMap bound loadMap
          let useLM := match p1 with | .bind q1 => varOnlyLoadedIn q1 eCons | _ => false
          let loadMap1 := match p1 with
            | .bind q1 => if useLM then (q1, rNm) :: loadMap0 else loadMap0
            | _ => loadMap0
          let (body', c1) := rewriteByteListExpr d stepped1 loadMap1 c eCons
          (wrapConsPat p0 p1 useLM bNm rNm body', c1)
        | none =>
          let (scrut', c1) := rewriteByteListExpr d stepped loadMap c scrut
          let hNm := zbsHasVar c1
          let bNm := zbsByteVar c1
          let rNm := zbsRestVar c1
          let c2 := c1 + 1
          let steppedCons :=
            match scrut with
            | .var sVar =>
              if (loadMap.lookup sVar).isNone then (sVar, bNm, rNm) :: stepped else stepped
            | _ => stepped
          let bound := p0.bindingNames ++ p1.bindingNames
          let stepped1 := dropBoundStepped bound steppedCons
          let loadMap0 := dropBoundLoadMap bound loadMap
          let useLM := match p1 with | .bind q1 => varOnlyLoadedIn q1 eCons | _ => false
          let loadMap1 := match p1 with
            | .bind q1 => if useLM then (q1, rNm) :: loadMap0 else loadMap0
            | _ => loadMap0
          let (body', c3) := rewriteByteListExpr d stepped1 loadMap1 c2 eCons
          let eCons' := wrapConsPat p0 p1 useLM bNm rNm body'
          (.letValue (.tuple [.bind hNm, .bind bNm, .bind rNm])
            (callE "IxVMIO::stream_step" [scrut'])
            (Lower.seqE (.builtin (.assertEq (Lower.assertion "ByteList cons expected"))
              [vE hNm, litE 1]) eCons'), c3)
      | some eNil, none =>
        let (scrut', c1) := rewriteByteListExpr d stepped loadMap c scrut
        let hNm := zbsHasVar c1
        let bNm := zbsByteVar c1
        let rNm := zbsRestVar c1
        let c2 := c1 + 1
        let (eNil', c3) := rewriteByteListExpr d stepped loadMap c2 eNil
        (.letValue (.tuple [.bind hNm, .bind bNm, .bind rNm])
          (callE "IxVMIO::stream_step" [scrut'])
          (Lower.seqE (.builtin (.assertEq (Lower.assertion "ByteList nil expected"))
            [vE hNm, litE 0]) eNil'), c3)
      | none, none =>
        let (scrut', c1) := rewriteByteListExpr d stepped loadMap c scrut
        let (arms', c2) := rewriteByteListArms d stepped loadMap c1 arms
        (.matchValue scrut' arms', c2)
    else
      let (scrut', c1) := rewriteByteListExpr d stepped loadMap c scrut
      let (arms', c2) := rewriteByteListArms d stepped loadMap c1 arms
      (.matchValue scrut' arms', c2)
  | .letValue p val body =>
    let (val', c1) := rewriteByteListExpr d stepped loadMap c val
    let bound := p.bindingNames
    let (body', c2) := rewriteByteListExpr d (dropBoundStepped bound stepped)
      (dropBoundLoadMap bound loadMap) c1 body
    (.letValue p val' body', c2)
  | .tuple xs =>
    let (xs', c1) := rewriteByteListExprList d stepped loadMap c xs
    (.tuple xs', c1)
  | .array xs =>
    let (xs', c1) := rewriteByteListExprList d stepped loadMap c xs
    (.array xs', c1)
  | .constructAs ps t ctor xs =>
    let (xs', c1) := rewriteByteListExprList d stepped loadMap c xs
    (.constructAs ps t ctor xs', c1)
  | .record h xs =>
    let (xs', c1) := rewriteByteListExprList d stepped loadMap c xs
    (.record h xs', c1)
  | .update ps xs =>
    let (xs', c1) := rewriteByteListExprList d stepped loadMap c xs
    (.update ps xs', c1)
  | .builtin op xs =>
    let (xs', c1) := rewriteByteListExprList d stepped loadMap c xs
    (.builtin op xs', c1)
  | .call nm targs xs =>
    let (xs', c1) := rewriteByteListExprList d stepped loadMap c xs
    (.call nm targs xs', c1)
  | .repeat x n =>
    let (x', c1) := rewriteByteListExpr d stepped loadMap c x
    (.repeat x' n, c1)
  | .index x i =>
    let (x', c1) := rewriteByteListExpr d stepped loadMap c x
    (.index x' i, c1)
  | .slice x a b =>
    let (x', c1) := rewriteByteListExpr d stepped loadMap c x
    (.slice x' a b, c1)
  | .member x f =>
    let (x', c1) := rewriteByteListExpr d stepped loadMap c x
    (.member x' f, c1)
  | .project x i =>
    let (x', c1) := rewriteByteListExpr d stepped loadMap c x
    (.project x' i, c1)
  | .store x =>
    let (x', c1) := rewriteByteListExpr d stepped loadMap c x
    (.store x', c1)
  | .hint t k ch =>
    let (k', c1) := rewriteByteListExpr d stepped loadMap c k
    (.hint t k' ch, c1)
  | .neg x =>
    let (x', c1) := rewriteByteListExpr d stepped loadMap c x
    (.neg x', c1)
  | .binary op l r =>
    let (l', c1) := rewriteByteListExpr d stepped loadMap c l
    let (r', c2) := rewriteByteListExpr d stepped loadMap c1 r
    (.binary op l' r', c2)
  | .literal n => (.literal n, c)
  | .var x => (.var x, c)
  | .global nm targs => (.global nm targs, c)
  | .control k b => (.control k b, c)
termination_by e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := sizeOf_firstNilArm_lt ‹firstNilArm _ _ = some _›; omega)
    | (have := sizeOf_firstConsArm_lt ‹firstConsArm _ _ = some _›; omega)

def rewriteByteListExprList (d : WitnessIO.DataByteListDesc)
    (stepped : List (String × String × String))
    (loadMap : List (String × String)) (c : Nat) : List Expr → List Expr × Nat
  | [] => ([], c)
  | x :: xs =>
    let (x', c1) := rewriteByteListExpr d stepped loadMap c x
    let (xs', c2) := rewriteByteListExprList d stepped loadMap c1 xs
    (x' :: xs', c2)
termination_by xs => sizeOf xs

def rewriteByteListArms (d : WitnessIO.DataByteListDesc)
    (stepped : List (String × String × String))
    (loadMap : List (String × String)) (c : Nat) :
    List (Pat × Expr) → List (Pat × Expr) × Nat
  | [] => ([], c)
  | (p, b) :: rest =>
    let bound := p.bindingNames
    let (b', c1) := rewriteByteListExpr d (dropBoundStepped bound stepped)
      (dropBoundLoadMap bound loadMap) c b
    let (rest', c2) := rewriteByteListArms d stepped loadMap c1 rest
    ((p, b') :: rest', c2)
termination_by arms => sizeOf arms

end

theorem rewriteByteListExpr_load_nonVar (d : WitnessIO.DataByteListDesc)
    (stepped : List (String × String × String))
    (loadMap : List (String × String)) (c : Nat) {e : Expr}
    (hNV : ∀ x, e ≠ .var x) :
    rewriteByteListExpr d stepped loadMap c (.load e) =
      let (e', c1) := rewriteByteListExpr d stepped loadMap c e
      (.load e', c1) := by
  cases e with
  | var x => exact absurd rfl (hNV x)
  | _ => rw [rewriteByteListExpr]; intro x hx; cases hx

theorem rewriteByteListExpr_matchValue_some_some (d : WitnessIO.DataByteListDesc)
    (stepped : List (String × String × String))
    (loadMap : List (String × String)) (c : Nat)
    {scrut : Expr} {arms : List (Pat × Expr)} {eNil : Expr} {p0 p1 : Pat} {eCons : Expr}
    (hBL : armsMatchByteList d arms = true)
    (hNil : firstNilArm d arms = some eNil)
    (hCons : firstConsArm d arms = some (p0, p1, eCons)) :
    rewriteByteListExpr d stepped loadMap c (.matchValue scrut arms) =
      let (scrut', c1) := rewriteByteListExpr d stepped loadMap c scrut
      let hNm := zbsHasVar c1
      let bNm := zbsByteVar c1
      let rNm := zbsRestVar c1
      let c2 := c1 + 1
      let (eNil', c3) := rewriteByteListExpr d stepped loadMap c2 eNil
      let steppedCons :=
        match scrut with
        | .var sVar =>
          if (loadMap.lookup sVar).isNone then (sVar, bNm, rNm) :: stepped else stepped
        | _ => stepped
      let bound := p0.bindingNames ++ p1.bindingNames
      let stepped1 := dropBoundStepped bound steppedCons
      let loadMap0 := dropBoundLoadMap bound loadMap
      let useLM := match p1 with | .bind q1 => varOnlyLoadedIn q1 eCons | _ => false
      let loadMap1 := match p1 with
        | .bind q1 => if useLM then (q1, rNm) :: loadMap0 else loadMap0
        | _ => loadMap0
      let (body', c4) := rewriteByteListExpr d stepped1 loadMap1 c3 eCons
      let eCons' := wrapConsPat p0 p1 useLM bNm rNm body'
      (.letValue (.tuple [.bind hNm, .bind bNm, .bind rNm])
        (callE "IxVMIO::stream_step" [scrut'])
        (Lower.matchE (vE hNm) [(.literal 0, eNil'), (.wildcard, eCons')]), c4) := by
  rw [rewriteByteListExpr.eq_def]; dsimp only
  simp only [hBL, ↓reduceIte]
  split
  · rename_i h1 h2
    rw [hNil] at h1; injection h1 with h1; subst h1
    rw [hCons] at h2; injection h2 with h2
    simp only [Prod.mk.injEq] at h2
    rcases h2 with ⟨rfl, rfl, rfl⟩
    rfl
  · simp_all
  · simp_all
  · simp_all

theorem rewriteByteListExpr_matchValue_none_some (d : WitnessIO.DataByteListDesc)
    (stepped : List (String × String × String))
    (loadMap : List (String × String)) (c : Nat)
    {scrut : Expr} {arms : List (Pat × Expr)} {p0 p1 : Pat} {eCons : Expr}
    (hBL : armsMatchByteList d arms = true)
    (hNil : firstNilArm d arms = none)
    (hCons : firstConsArm d arms = some (p0, p1, eCons)) :
    rewriteByteListExpr d stepped loadMap c (.matchValue scrut arms) =
      match lookupSteppedScrut stepped scrut with
      | some (bNm, rNm) =>
        let bound := p0.bindingNames ++ p1.bindingNames
        let stepped1 := dropBoundStepped bound stepped
        let loadMap0 := dropBoundLoadMap bound loadMap
        let useLM := match p1 with | .bind q1 => varOnlyLoadedIn q1 eCons | _ => false
        let loadMap1 := match p1 with
          | .bind q1 => if useLM then (q1, rNm) :: loadMap0 else loadMap0
          | _ => loadMap0
        let (body', c1) := rewriteByteListExpr d stepped1 loadMap1 c eCons
        (wrapConsPat p0 p1 useLM bNm rNm body', c1)
      | none =>
        let (scrut', c1) := rewriteByteListExpr d stepped loadMap c scrut
        let hNm := zbsHasVar c1
        let bNm := zbsByteVar c1
        let rNm := zbsRestVar c1
        let c2 := c1 + 1
        let steppedCons :=
          match scrut with
          | .var sVar =>
            if (loadMap.lookup sVar).isNone then (sVar, bNm, rNm) :: stepped else stepped
          | _ => stepped
        let bound := p0.bindingNames ++ p1.bindingNames
        let stepped1 := dropBoundStepped bound steppedCons
        let loadMap0 := dropBoundLoadMap bound loadMap
        let useLM := match p1 with | .bind q1 => varOnlyLoadedIn q1 eCons | _ => false
        let loadMap1 := match p1 with
          | .bind q1 => if useLM then (q1, rNm) :: loadMap0 else loadMap0
          | _ => loadMap0
        let (body', c3) := rewriteByteListExpr d stepped1 loadMap1 c2 eCons
        let eCons' := wrapConsPat p0 p1 useLM bNm rNm body'
        (.letValue (.tuple [.bind hNm, .bind bNm, .bind rNm])
          (callE "IxVMIO::stream_step" [scrut'])
          (Lower.seqE (.builtin (.assertEq (Lower.assertion "ByteList cons expected"))
            [vE hNm, litE 1]) eCons'), c3) := by
  rw [rewriteByteListExpr.eq_def]; dsimp only
  simp only [hBL, ↓reduceIte]
  split
  · simp_all
  · rename_i h2
    rw [hCons] at h2; injection h2 with h2
    simp only [Prod.mk.injEq] at h2
    rcases h2 with ⟨rfl, rfl, rfl⟩
    rfl
  · simp_all
  · simp_all

theorem rewriteByteListExpr_matchValue_some_none (d : WitnessIO.DataByteListDesc)
    (stepped : List (String × String × String))
    (loadMap : List (String × String)) (c : Nat)
    {scrut : Expr} {arms : List (Pat × Expr)} {eNil : Expr}
    (hBL : armsMatchByteList d arms = true)
    (hNil : firstNilArm d arms = some eNil)
    (hCons : firstConsArm d arms = none) :
    rewriteByteListExpr d stepped loadMap c (.matchValue scrut arms) =
      let (scrut', c1) := rewriteByteListExpr d stepped loadMap c scrut
      let hNm := zbsHasVar c1
      let bNm := zbsByteVar c1
      let rNm := zbsRestVar c1
      let c2 := c1 + 1
      let (eNil', c3) := rewriteByteListExpr d stepped loadMap c2 eNil
      (.letValue (.tuple [.bind hNm, .bind bNm, .bind rNm])
        (callE "IxVMIO::stream_step" [scrut'])
        (Lower.seqE (.builtin (.assertEq (Lower.assertion "ByteList nil expected"))
          [vE hNm, litE 0]) eNil'), c3) := by
  rw [rewriteByteListExpr.eq_def]; dsimp only
  simp only [hBL, ↓reduceIte]
  split <;> simp_all

theorem rewriteByteListExpr_matchValue_none_none (d : WitnessIO.DataByteListDesc)
    (stepped : List (String × String × String))
    (loadMap : List (String × String)) (c : Nat)
    {scrut : Expr} {arms : List (Pat × Expr)}
    (hBL : armsMatchByteList d arms = true)
    (hNil : firstNilArm d arms = none)
    (hCons : firstConsArm d arms = none) :
    rewriteByteListExpr d stepped loadMap c (.matchValue scrut arms) =
      let (scrut', c1) := rewriteByteListExpr d stepped loadMap c scrut
      let (arms', c2) := rewriteByteListArms d stepped loadMap c1 arms
      (.matchValue scrut' arms', c2) := by
  rw [rewriteByteListExpr.eq_def]; dsimp only
  simp only [hBL, ↓reduceIte]
  split <;> simp_all

theorem rewriteByteListExpr_matchValue_false (d : WitnessIO.DataByteListDesc)
    (stepped : List (String × String × String))
    (loadMap : List (String × String)) (c : Nat)
    {scrut : Expr} {arms : List (Pat × Expr)}
    (hBL : armsMatchByteList d arms = false) :
    rewriteByteListExpr d stepped loadMap c (.matchValue scrut arms) =
      let (scrut', c1) := rewriteByteListExpr d stepped loadMap c scrut
      let (arms', c2) := rewriteByteListArms d stepped loadMap c1 arms
      (.matchValue scrut' arms', c2) := by
  rw [rewriteByteListExpr.eq_def]; dsimp only
  simp only [hBL, Bool.false_eq_true, ↓reduceIte]

/-- Rewrite one `Lower.Fn` replacing pure byte-list enum `d` with `Bytes::Stream`. -/
def rewriteByteListFn (d : WitnessIO.DataByteListDesc) (f : Fn) : Fn :=
  { f with
    params := f.params.map fun (nm, ty) => (nm, rewriteByteListTy d.enumName ty)
    result := rewriteByteListTy d.enumName f.result
    body := (rewriteByteListExpr d [] [] 0 f.body).1 }

/-- Rewrite an entire `Aiur.Generic.Program Nat`, removing `d.enumName` from `enums` and
replacing it everywhere with `Bytes::Stream` (`&Lists::Node<UInt8::U8>`). -/
def rewriteByteListProgram (d : WitnessIO.DataByteListDesc)
    (prog : Aiur.Generic.Program Nat) : Aiur.Generic.Program Nat :=
  let enums' := prog.enums.filterMap fun ed =>
    if ed.name == d.enumName then none
    else some { ed with
      constructors := ed.constructors.map fun c =>
        { c with fields := rewriteByteListTyList d.enumName c.fields } }
  { prog with
    enums := enums'
    functions := prog.functions.map (rewriteByteListFn d) }

/-- Infer a pure unboxed `ByteList` enum descriptor (`Nil | Cons(Field, &D)`) from
active `ixvm.io.*` / `blake3.*` bindings, eligible for zero-copy `Bytes::Stream` lowering. -/
def inferPureByteListDesc? (enums : List Aiur.Generic.EnumDecl) (fns : List Fn)
    (bound : List (String × CompressionOp)) : Option WitnessIO.DataByteListDesc :=
  bound.findSome? fun (nm, op) =>
    match fns.find? (·.name == nm) with
    | none => none
    | some fnDef =>
      let fromTy (ty : Lower.Ty) : Option WitnessIO.DataByteListDesc :=
        findDataByteListDesc enums ty
      match op with
      | .witness .ixvmReadClaim | .witness .ixvmReadStream
      | .witness .ixvmReadChannelWords | .witness .ixvmReadAuthClaim
      | .witness .ixvmReadAuthChannel => fromTy fnDef.result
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

/-- Apply `lowerCompressionOps` (with automatic zero-copy `ByteList` → `Bytes::Stream`
elimination whenever a pure `ByteList` enum is inferred from active `ixvm.io.*`/`blake3.*`
bindings and satisfies `canElimByteList`) to a `TypedLower.LoweredProgram` and recompute
its minimal `TableTier`. -/
def lowerCompressionProgram (cfg : CompressionConfig) (lp : LoweredProgram) : LoweredProgram :=
  let cfg' := if cfg.enums.isEmpty then { cfg with enums := lp.program.enums } else cfg
  let active := cfg'.bindings.filter (fun b => compressionOpEnabled cfg' b.op)
  let activePairs := active.map fun b => (b.fnName, b.op)
  let hasMainEntry := lp.program.functions.any (·.name.startsWith "main")
  let pureBL? :=
    if active.isEmpty || !hasMainEntry then none
    else match inferPureByteListDesc? cfg'.enums lp.program.functions activePairs with
      | some d => if canElimByteList d lp.program then some d else none
      | none => none
  match pureBL? with
  | some d =>
    let objBL := inferObjByteListDesc? cfg'.enums lp.program.functions activePairs
    let prog1 := rewriteByteListProgram d lp.program
    let active1 := active.map fun b =>
      match b.op with
      | .blake3 .hash => { b with canInline := false }
      | _ => b
    let cfg1 : CompressionConfig :=
      { cfg' with bindings := active1, enums := prog1.enums }
    let fns1 := lowerCompressionOpsCoreWithForModulus cfg1.ambientModulus cfg1 prog1.functions objBL true
    let fns' := match cfg1.pruneRoots with
      | some roots => pruneUnreachable roots fns1
      | none => fns1
    let tier' := FieldLower.computeTier fns'
    { lp with
      program := { prog1 with functions := fns' }
      tier := tier' }
  | none =>
    let fns' := lowerCompressionOpsForModulus cfg'.ambientModulus cfg' lp.program.functions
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
    (enums : List Aiur.Generic.EnumDecl := [])
    (allowParamMod : Bool := false) : List CompressionBinding :=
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
        else if allowParamMod && fnDef.params.length == fop.arity + 1 then
          some { fnName := nm, op, dropFirstParam := true, canInline := true }
        else none
      | _ =>
        if (compressionOpBody op fnDef.params fnDef.result enums objBL).isSome then
          let canInl := match op with
            | .goldilocks .toU64Bytes => false
            | .blake3 .hashWords => false
            | .blake3 .hash =>
              match fnDef.params with
              | [(_, bsTy)] =>
                bsTy == WitnessIO.byteStreamTy && fnDef.result == blake3DigestTy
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
  have hvars : isPlainList (paramNames.map vE) = true := by
    induction paramNames with
    | nil => rfl
    | cons _ _ ih => simpa [isPlainList, isPlainExpr, vE] using ih
  unfold aliasEntryBody
  cases assertOk <;> simp [callE, litE, isPlainExpr, isPlainList, hvars]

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
  let enumsHavePrefix (pfx : String) : Bool :=
    prog.enums.any fun ed => ed.constructors.any fun c => tyListHasPrefix pfx c.fields
  let needBytes := needBlake3 || needStarkIO || needKzgIO || needIxvmIO ||
    fns.any (fnHasPrefix "Bytes::") || enumsHavePrefix "Bytes::"
  let needLists := needBytes || needBlake3 || needStarkIO || needKzgIO || needIxvmIO ||
    fns.any (fnHasPrefix "Lists::") || enumsHavePrefix "Lists::"
  let needU64 := lp.tier == .u64 || needBlake3
  let needU32 := lp.tier == .u32 || needU64 || needKzgIO || needIxvmIO
  let needU8 := needU32 || needGoldilocks || needBytes || needStarkIO || needIxvmIO ||
    enumsHavePrefix "UInt8::"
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
