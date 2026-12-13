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

/-- Lowered body of a 6-argument `blake3.compress` whose chaining value and result are
`UInt32::U32` structs while the message block and the four scalars are `.field` (or boxed
`Obj`), the shape `--field-lower` gives a `UInt32` record used only as compression input. -/
def blake3CompressMixedBody (sCv : U32StructSpec) (sM : FieldWordsStructSpec)
    (sOut : U32StructSpec) (cv m ctrLo ctrHi blockLen flags : String)
    (loIsObj hiIsObj lenIsObj flIsObj : Bool) : Expr :=
  let cvArr : Expr :=
    .array ((List.range 8).map fun i => vE ("_b3_c" ++ String.ofList (Lower.natDigits i)))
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
    [ u32StructPat sCv "_b3_c" 8
    , fieldWordsStructPat sM "_b3_m" 16
    , scPat loIsObj "_b3_lo", scPat hiIsObj "_b3_hi",
      scPat lenIsObj "_b3_len", scPat flIsObj "_b3_fl" ]
  let rhs : Expr := .tuple [vE cv, vE m, vE ctrLo, vE ctrHi, vE blockLen, vE flags]
  .letValue pat rhs <|
    letE "_b3_lob" (callE "UInt32::to_bytes" [callE "UInt32::from_field" [vE "_b3_lo"]]) <|
    letE "_b3_hib" (callE "UInt32::to_bytes" [callE "UInt32::from_field" [vE "_b3_hi"]]) <|
      wrapDigest32Result sOut rawCall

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
        | _, _, _ =>
          match findU32StructSpec enums 8 cvTy, findFieldWordsStructSpec enums 16 mTy,
                findU32StructSpec enums 8 resultTy with
          | some sCv, some sM, some sOut =>
            some (blake3CompressMixedBody sCv sM sOut cv m ctrLo ctrHi blockLen flags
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
              let named := (fnDef.result :: fnDef.params.map Prod.snd).filterMap fun
                | .named n [] => enums.find? (·.name == n)
                | _ => none
              throw s!"compression intrinsic '{intrName}' on {nm} failed signature match: \
                params={reprStr fnDef.params}, result={reprStr fnDef.result}, \
                types={reprStr named}"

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
    · cases h
    · split at h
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
    · cases h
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
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg; subst hg
      exact isPlainExpr_limbsByteListToStreamBody _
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

private theorem unwrapDigestWordsParam_plain {enums : List Aiur.Generic.EnumDecl}
    {p : String × Lower.Ty} {wordEs : List Expr} {wrap : Expr → Expr}
    (h : unwrapDigestWordsParam enums p = some (wordEs, wrap)) :
    isPlainList wordEs = true ∧
      ∀ body, isPlainExpr body = true → isPlainExpr (wrap body) = true := by
  unfold unwrapDigestWordsParam at h
  cases hf : findDigestWordsSpec enums p.2 with
  | none => rw [hf] at h; cases h
  | some dw =>
    rcases dw with ⟨dKey, isObjs⟩
    rw [hf] at h
    injection h with h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨isPlainList_vars _, fun body hb => by simp [isPlainExpr, vE, hb]⟩

private theorem unwrapChannelWordsArgs_plain {enums : List Aiur.Generic.EnumDecl}
    {params : List (String × Lower.Ty)} {chE : Expr} {wordEs : List Expr} {wrap : Expr → Expr}
    (h : unwrapChannelWordsArgs enums params = some (chE, wordEs, wrap)) :
    isPlainExpr chE = true ∧ isPlainList wordEs = true ∧
      ∀ body, isPlainExpr body = true → isPlainExpr (wrap body) = true := by
  unfold unwrapChannelWordsArgs at h
  split at h
  · rename_i pCh pKey
    cases h1 : unwrapScalarParam pCh with
    | none => rw [h1] at h; cases h
    | some ew1 =>
      rcases ew1 with ⟨c1, w1⟩
      rw [h1] at h
      cases h2 : unwrapDigestWordsParam enums pKey with
      | none => rw [h2] at h; cases h
      | some ew2 =>
        rcases ew2 with ⟨ws2, w2⟩
        rw [h2] at h
        injection h with h
        obtain ⟨rfl, hrest⟩ := Prod.mk.inj h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hrest
        obtain ⟨hc1, hw1⟩ := unwrapScalarParam_plain h1
        obtain ⟨hws2, hw2⟩ := unwrapDigestWordsParam_plain h2
        exact ⟨hc1, hws2, fun body hb => hw1 _ (hw2 _ hb)⟩
  · rename_i pCh p0 p1 p2 p3 p4 p5 p6 p7
    cases hu : unwrapScalarParams [pCh, p0, p1, p2, p3, p4, p5, p6, p7] with
    | none => rw [hu] at h; cases h
    | some ew =>
      rcases ew with ⟨es, w⟩
      rw [hu] at h
      cases es with
      | nil => cases h
      | cons c1 ws =>
        injection h with h
        obtain ⟨rfl, hrest⟩ := Prod.mk.inj h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hrest
        obtain ⟨hes, hw⟩ := unwrapScalarParams_plain hu
        simp only [isPlainList, Bool.and_eq_true] at hes
        exact ⟨hes.1, hes.2, hw⟩
  · cases h

private theorem assertWordsEq8_plain (digVar : String) :
    ∀ (ws : List Expr) (i : Nat) (body : Expr),
      isPlainList ws = true → isPlainExpr body = true →
      isPlainExpr (assertWordsEq8 digVar ws i body) = true
  | [], _, _, _, hb => hb
  | w :: ws, i, body, hws, hb => by
    simp only [isPlainList, Bool.and_eq_true] at hws
    simp only [assertWordsEq8, Lower.seqE, isPlainExpr, isPlainList, vE,
      hws.1, Bool.and_true, Bool.true_and]
    exact assertWordsEq8_plain digVar ws (i + 1) body hws.2 hb

private theorem authStreamExpr_plain {streamExpr outOfStream : Expr} {expectedWords : List Expr}
    (hs : isPlainExpr streamExpr = true) (hw : isPlainList expectedWords = true)
    (ho : isPlainExpr outOfStream = true) :
    isPlainExpr (authStreamExpr streamExpr expectedWords outOfStream) = true := by
  simp only [authStreamExpr, letE, callE, vE, isPlainExpr, isPlainList,
    hs, Bool.true_and, Bool.and_true]
  exact assertWordsEq8_plain "_auth_dig" expectedWords 0 outOfStream hw ho

private theorem finishStreamResult_plain {enums : List Aiur.Generic.EnumDecl}
    {objByteList? : Option WitnessIO.DataByteListDesc}
    {resultTy : Lower.Ty} {raw out : Expr}
    (hraw : isPlainExpr raw = true)
    (h : finishStreamResult enums objByteList? resultTy raw = some out) :
    isPlainExpr out = true := by
  unfold finishStreamResult at h
  split at h
  · injection h with h; subst h; exact hraw
  · exact streamToByteListCall?_plain hraw h

private theorem isPlainExpr_wrapExtGlStructResult (s : ExtGlStructSpec) {raw : Expr}
    (hraw : isPlainExpr raw = true) :
    isPlainExpr (wrapExtGlStructResult s raw) = true := by
  unfold wrapExtGlStructResult
  rcases s with ⟨_, _, o0, o1, o2⟩
  cases o0 <;> cases o1 <;> cases o2 <;>
    simp [letE, Lower.natE, Lower.mk, vE, isPlainExpr, isPlainList, hraw]

private theorem isPlainList_map_u64Byte (isObjs : List Bool) :
    ∀ (is : List Nat),
      isPlainList (is.map fun i =>
        let b := callE "UInt8::to_field" [.index (vE "_cg_u64b") i]
        if isObjs.getD i false then Lower.natE b else b) = true
  | [] => rfl
  | i :: rest => by
    simp only [List.map_cons, isPlainList, Bool.and_eq_true]
    refine ⟨?_, isPlainList_map_u64Byte isObjs rest⟩
    cases isObjs.getD i false <;> rfl

private theorem isPlainExpr_wrapU64BytesResult (d : WitnessIO.DigestWordsDesc)
    (isObjs : List Bool) {raw : Expr} (hraw : isPlainExpr raw = true) :
    isPlainExpr (wrapU64BytesResult d isObjs raw) = true := by
  simp only [wrapU64BytesResult, letE, isPlainExpr, hraw, Bool.true_and]
  exact isPlainList_map_u64Byte isObjs (List.range 8)

private theorem isPlainExpr_wrapDigest32Result (s : U32StructSpec) {raw : Expr}
    (hraw : isPlainExpr raw = true) :
    isPlainExpr (wrapDigest32Result s raw) = true := by
  simp [wrapDigest32Result, letE, vE, isPlainExpr, isPlainList, hraw, List.range_succ]

private theorem isPlainExpr_blake3CompressStructBody (sCv sM sOut : U32StructSpec)
    (cv m ctrLo ctrHi blockLen flags : String) :
    isPlainExpr (blake3CompressStructBody sCv sM sOut cv m ctrLo ctrHi blockLen flags) = true := by
  unfold blake3CompressStructBody
  simp only [isPlainExpr, isPlainList, vE, letE, callE, Bool.and_true, Bool.true_and]
  exact isPlainExpr_wrapDigest32Result sOut (by
    simp [isPlainExpr, isPlainList, List.range_succ])

private theorem isPlainExpr_wrapFieldDigest32Result (d : WitnessIO.DigestWordsDesc)
    (isObjs : List Bool) {raw : Expr} (hraw : isPlainExpr raw = true) :
    isPlainExpr (wrapFieldDigest32Result d isObjs raw) = true := by
  simp only [wrapFieldDigest32Result, letE, callE, isPlainExpr, isPlainList, hraw,
    WitnessIO.isPlainExpr_fields8ToDigestWordsMixedExpr, Bool.and_true]

private theorem isPlainExpr_blake3CompressFieldStructBody (sCv sM : FieldWordsStructSpec)
    (dOut : WitnessIO.DigestWordsDesc) (outIsObjs : List Bool)
    (cv m ctrLo ctrHi blockLen flags : String)
    (loIsObj hiIsObj lenIsObj flIsObj : Bool) :
    isPlainExpr (blake3CompressFieldStructBody sCv sM dOut outIsObjs
      cv m ctrLo ctrHi blockLen flags loIsObj hiIsObj lenIsObj flIsObj) = true := by
  unfold blake3CompressFieldStructBody
  simp only [isPlainExpr, isPlainList, vE, letE, callE, Bool.and_true, Bool.true_and]
  exact isPlainExpr_wrapFieldDigest32Result dOut outIsObjs (by
    simp [isPlainExpr, isPlainList, List.range_succ])

private theorem isPlainExpr_blake3CompressMixedBody (sCv : U32StructSpec)
    (sM : FieldWordsStructSpec) (sOut : U32StructSpec)
    (cv m ctrLo ctrHi blockLen flags : String)
    (loIsObj hiIsObj lenIsObj flIsObj : Bool) :
    isPlainExpr (blake3CompressMixedBody sCv sM sOut cv m ctrLo ctrHi blockLen flags
      loIsObj hiIsObj lenIsObj flIsObj) = true := by
  unfold blake3CompressMixedBody
  simp only [isPlainExpr, isPlainList, vE, letE, callE, Bool.and_true, Bool.true_and]
  exact isPlainExpr_wrapDigest32Result sOut (by
    simp [isPlainExpr, isPlainList, List.range_succ])

private theorem isPlainExpr_wrapDigestBytesResult (s : DigestBytesStructSpec) (fsVar : String) :
    isPlainExpr (wrapDigestBytesResult s fsVar) = true := by
  have hInner : ∀ w : Nat, ∀ js : List Nat,
      isPlainList (js.map fun j =>
        let e : Expr := .index (vE fsVar) (8 * w + j)
        if s.u64IsObjs.getD j false then Lower.natE e else e) = true := by
    intro w js
    induction js with
    | nil => rfl
    | cons j rest ih =>
      simp only [List.map_cons, isPlainList, ih, Bool.and_true]
      split <;> rfl
  have hOuter : ∀ ws : List Nat,
      isPlainList (ws.map fun w =>
        (Expr.construct s.u64Desc.enumName (some []) s.u64Desc.mkCtor
          ((List.range 8).map fun j =>
            let e : Expr := .index (vE fsVar) (8 * w + j)
            if s.u64IsObjs.getD j false then Lower.natE e else e))) = true := by
    intro ws
    induction ws with
    | nil => rfl
    | cons w rest ih =>
      simp only [List.map_cons, isPlainList, isPlainExpr, hInner w (List.range 8), ih, Bool.and_self]
  simpa [wrapDigestBytesResult, isPlainExpr] using hOuter (List.range 4)

private theorem isPlainExpr_blake3MmcsCompressBody (sA sB sOut : DigestBytesStructSpec)
    (a b : String) :
    isPlainExpr (blake3MmcsCompressBody sA sB sOut a b) = true := by
  have hVars : ∀ (pfx : String) (is : List Nat),
      isPlainList (is.map fun i => vE (pfx ++ String.ofList (Lower.natDigits i))) = true := by
    intro pfx is
    induction is with
    | nil => rfl
    | cons i rest ih =>
      simp only [List.map_cons, isPlainList, ih, Bool.and_true]
      rfl
  have hLits : ∀ ns : List Nat, isPlainList (ns.map litE) = true := by
    intro ns
    induction ns with
    | nil => rfl
    | cons n rest ih =>
      simp only [List.map_cons, isPlainList, ih, Bool.and_true]
      rfl
  have hWords : ∀ arrVar : String, isPlainList (u32WordsFromAddrVar arrVar) = true := by
    intro arrVar
    simp [u32WordsFromAddrVar, callE, vE, isPlainExpr, isPlainList, List.range_succ]
  have hApp : ∀ xs ys : List Expr,
      isPlainList xs = true → isPlainList ys = true → isPlainList (xs ++ ys) = true := by
    intro xs ys hx hy
    induction xs with
    | nil => exact hy
    | cons x rest ih =>
      simp only [List.cons_append, isPlainList, Bool.and_eq_true] at hx ⊢
      exact ⟨hx.1, ih hx.2⟩
  have hv : ∀ x : String, isPlainExpr (vE x) = true := fun _ => rfl
  have hl : ∀ n : Nat, isPlainExpr (litE n) = true := fun _ => rfl
  unfold blake3MmcsCompressBody
  simp only [letE, callE, isPlainExpr, isPlainList, Bool.and_true,
    hVars, hLits, hWords, hApp, hv, hl, isPlainExpr_wrapDigestBytesResult, List.replicate]

private theorem isPlainExpr_extCallWrap (enums : List Aiur.Generic.EnumDecl)
    (qname : String) (resultTy : Lower.Ty)
    {args : List Expr} (hargs : isPlainList args = true) {e : Expr}
    (h : (if resultTy == extArrayTy then some (callE qname args)
          else if resultTy == extTupleTy then
            some (letE "_cg_ext" (callE qname args)
              (.tuple [.index (vE "_cg_ext") 0, .index (vE "_cg_ext") 1, .index (vE "_cg_ext") 2]))
          else match findExtGlStructSpec enums resultTy with
            | some sRes => some (wrapExtGlStructResult sRes (callE qname args))
            | none => none) = some e) :
    isPlainExpr e = true := by
  split at h
  · injection h with h; subst h
    simp [callE, isPlainExpr, hargs]
  · split at h
    · injection h with h; subst h
      simp [letE, callE, vE, isPlainExpr, isPlainList, hargs]
    · cases hf : findExtGlStructSpec enums resultTy with
      | none => simp [hf] at h
      | some sRes =>
        simp only [hf, Option.some.injEq] at h; subst h
        exact isPlainExpr_wrapExtGlStructResult sRes (by simp [callE, isPlainExpr, hargs])

/-- Every function body produced by `compressionOpBody` is plain (`isPlainExpr = true`). -/
theorem compressionOpBody_plain {op : CompressionOp} {params : List (String × Lower.Ty)}
    {resultTy : Lower.Ty} {enums : List Aiur.Generic.EnumDecl}
    {objByteList? : Option WitnessIO.DataByteListDesc} {byteListAsStream : Bool} {e : Expr}
    (h : compressionOpBody op params resultTy enums objByteList? byteListAsStream = some e) :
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
    · cases params with
      | nil => cases h
      | cons p rest =>
        cases rest with
        | cons _ _ => cases h
        | nil =>
          rcases p with ⟨v, vTy⟩
          cases hf : findDigestWordsSpec enums resultTy with
          | none => simp [hf] at h
          | some dw =>
            rcases dw with ⟨dOut, isObjs⟩
            simp only [hf] at h
            split at h
            · injection h with h; subst h
              exact isPlainExpr_wrapU64BytesResult dOut isObjs rfl
            · cases hu : unwrapScalarParam (v, vTy) with
              | none => simp [hu] at h
              | some vw =>
                rcases vw with ⟨vE', wrap⟩
                simp only [hu, Option.some.injEq] at h; subst h
                obtain ⟨hvE', hwrap⟩ := unwrapScalarParam_plain hu
                exact hwrap _ (isPlainExpr_wrapU64BytesResult dOut isObjs
                  (by simp [callE, isPlainExpr, isPlainList, hvE']))
    · split at h
      · split at h
        · injection h with h; subst h
          simp [callE, isPlainExpr, isPlainList_paramVars]
        · cases h
      · split at h
        · split at h
          · exact isPlainExpr_extCallWrap enums _ _ (by simp [isPlainList, vE, isPlainExpr]) h
          · split at h
            · exact isPlainExpr_extCallWrap enums _ _ (by simp [isPlainList, vE, isPlainExpr]) h
            · split at h
              · rename_i sa sb
                cases hopt : (if resultTy == extArrayTy then
                    some (callE gop.qualifiedCall
                      [.array [vE "_cg_a0", vE "_cg_a1", vE "_cg_a2"],
                       .array [vE "_cg_b0", vE "_cg_b1", vE "_cg_b2"]])
                  else if resultTy == extTupleTy then
                    some (letE "_cg_ext" (callE gop.qualifiedCall
                      [.array [vE "_cg_a0", vE "_cg_a1", vE "_cg_a2"],
                       .array [vE "_cg_b0", vE "_cg_b1", vE "_cg_b2"]])
                      (.tuple [.index (vE "_cg_ext") 0, .index (vE "_cg_ext") 1, .index (vE "_cg_ext") 2]))
                  else match findExtGlStructSpec enums resultTy with
                    | some sRes =>
                      some (wrapExtGlStructResult sRes (callE gop.qualifiedCall
                        [.array [vE "_cg_a0", vE "_cg_a1", vE "_cg_a2"],
                         .array [vE "_cg_b0", vE "_cg_b1", vE "_cg_b2"]]))
                    | none => none) with
                | none => rw [hopt] at h; cases h
                | some inner =>
                  simp only [hopt, Option.map_some, Option.some.injEq] at h; subst h
                  have hInner := isPlainExpr_extCallWrap enums _ _
                    (by simp [isPlainList, vE, isPlainExpr]) hopt
                  simp [isPlainExpr, isPlainList, vE, hInner]
              · cases h
        · split at h
          · exact isPlainExpr_extCallWrap enums _ _ (by simp [isPlainList, vE, isPlainExpr]) h
          · split at h
            · exact isPlainExpr_extCallWrap enums _ _ (by simp [isPlainList, vE, isPlainExpr]) h
            · split at h
              · rename_i sa
                cases hopt : (if resultTy == extArrayTy then
                    some (callE gop.qualifiedCall [.array [vE "_cg_a0", vE "_cg_a1", vE "_cg_a2"]])
                  else if resultTy == extTupleTy then
                    some (letE "_cg_ext" (callE gop.qualifiedCall [.array [vE "_cg_a0", vE "_cg_a1", vE "_cg_a2"]])
                      (.tuple [.index (vE "_cg_ext") 0, .index (vE "_cg_ext") 1, .index (vE "_cg_ext") 2]))
                  else match findExtGlStructSpec enums resultTy with
                    | some sRes =>
                      some (wrapExtGlStructResult sRes
                        (callE gop.qualifiedCall [.array [vE "_cg_a0", vE "_cg_a1", vE "_cg_a2"]]))
                    | none => none) with
                | none => rw [hopt] at h; cases h
                | some inner =>
                  simp only [hopt, Option.map_some, Option.some.injEq] at h; subst h
                  have hInner := isPlainExpr_extCallWrap enums _ _
                    (by simp [isPlainList, vE, isPlainExpr]) hopt
                  simp [isPlainExpr, vE, hInner]
              · cases h
        · exact isPlainExpr_extCallWrap enums _ _ (by simp [isPlainList, vE, isPlainExpr]) h
        · exact isPlainExpr_extCallWrap enums _ _ (by simp [isPlainList, vE, isPlainExpr]) h
        · cases h
  | blake3 bop =>
    cases bop with
    | compress =>
      simp only [compressionOpBody] at h
      rcases params with _ | ⟨⟨cv, cvTy⟩, _ | ⟨⟨m, mTy⟩, _ | ⟨⟨ctrLo, tLo⟩, _ | ⟨⟨ctrHi, tHi⟩, _ | ⟨⟨blockLen, tLen⟩, _ | ⟨⟨flags, tFl⟩, _ | _⟩⟩⟩⟩⟩⟩
      all_goals try cases h
      dsimp only at h
      split at h
      · split at h
        · injection h with h; subst h
          exact isPlainExpr_blake3CompressStructBody _ _ _ _ _ _ _ _ _
        · cases h
      · split at h
        · split at h
          · injection h with h; subst h
            exact isPlainExpr_blake3CompressFieldStructBody _ _ _ _ _ _ _ _ _ _ _ _ _ _
          · split at h
            · injection h with h; subst h
              exact isPlainExpr_blake3CompressMixedBody _ _ _ _ _ _ _ _ _ _ _ _ _
            · cases h
        · cases h
    | mmcsCompress =>
      simp only [compressionOpBody] at h
      rcases params with _ | ⟨⟨a, aTy⟩, _ | ⟨⟨b, bTy⟩, _ | _⟩⟩
      all_goals try cases h
      dsimp only at h
      split at h
      · injection h with h; subst h
        exact isPlainExpr_blake3MmcsCompressBody _ _ _ _ _
      · cases h
    | hash =>
      simp only [compressionOpBody] at h
      cases params with
      | cons p1 rest1 =>
        cases rest1 with
        | nil =>
          dsimp only at h
          have hDigestBranch : ∀ (bsStream? : Option Expr),
              (∀ x, bsStream? = some x → isPlainExpr x = true) →
              (let bsS? := if p1.2 == WitnessIO.byteStreamTy then some (vE p1.1) else bsStream?
               match bsS?, findU32StructSpec enums 8 resultTy with
               | some bsStream, some sOut =>
                 some (wrapDigest32Result sOut (callE "Blake3::hash" [bsStream]))
               | _, _ =>
                 match bsS?, findDigestWordsSpec enums resultTy with
                 | some bsStream, some (dOut, isObjs) =>
                   some (wrapFieldDigest32Result dOut isObjs (callE "Blake3::hash" [bsStream]))
                 | _, _ =>
                   if byteListAsStream && p1.2 == WitnessIO.byteStreamTy && resultTy == WitnessIO.byteStreamTy then
                     some (callE "IxVMIO::address_to_stream"
                       [callE "Blake3::digest_bytes" [callE "Blake3::hash" [vE p1.1]]])
                   else if p1.2 == WitnessIO.byteStreamTy && resultTy == blake3DigestTy then
                     some (callE "Blake3::hash" [vE p1.1])
                   else none) = some e → isPlainExpr e = true := by
            intro bsStream? hbsPlain0 hdb
            dsimp only at hdb
            have hbsPlain : ∀ bsStream,
                (if p1.2 == WitnessIO.byteStreamTy then some (vE p1.1) else bsStream?) = some bsStream →
                isPlainExpr bsStream = true := by
              intro bsStream hbs
              split at hbs
              · injection hbs with hbs; subst hbs; rfl
              · exact hbsPlain0 _ hbs
            cases hs2 : (if p1.2 == WitnessIO.byteStreamTy then some (vE p1.1) else bsStream?) with
            | some bsStream =>
              cases hd2 : findU32StructSpec enums 8 resultTy with
              | some sOut =>
                simp only [hs2, hd2, Option.some.injEq] at hdb; subst hdb
                exact isPlainExpr_wrapDigest32Result sOut
                  (by simp [callE, isPlainExpr, isPlainList, hbsPlain _ hs2])
              | none =>
                cases hd3 : findDigestWordsSpec enums resultTy with
                | some dw =>
                  rcases dw with ⟨dOut, isObjs⟩
                  simp only [hs2, hd2, hd3, Option.some.injEq] at hdb; subst hdb
                  exact isPlainExpr_wrapFieldDigest32Result dOut isObjs
                    (by simp [callE, isPlainExpr, isPlainList, hbsPlain _ hs2])
                | none =>
                  simp only [hs2, hd2, hd3] at hdb
                  split at hdb
                  · injection hdb with hdb; subst hdb; rfl
                  · split at hdb
                    · injection hdb with hdb; subst hdb; rfl
                    · cases hdb
            | none =>
              simp only [hs2] at hdb
              split at hdb
              · injection hdb with hdb; subst hdb; rfl
              · split at hdb
                · injection hdb with hdb; subst hdb; rfl
                · cases hdb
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
              exact hDigestBranch (some bsStream) (fun _ hx => by
                injection hx with hx; subst hx; exact byteListToStreamCall?_plain hs) h
          | none =>
            simp only [hs] at h
            exact hDigestBranch none (fun _ hx => by cases hx) h
        | cons _ _ => cases h
      | nil => cases h
    | hashWords =>
      simp only [compressionOpBody] at h
      cases params with
      | cons p1 rest1 =>
        cases rest1 with
        | nil =>
          dsimp only at h
          have hbsPlain : ∀ bsStream,
              (if p1.2 == WitnessIO.byteStreamTy then some (vE p1.1)
               else byteListToStreamCall? enums objByteList? p1.1 p1.2) = some bsStream →
              isPlainExpr bsStream = true := by
            intro bsStream hbs
            split at hbs
            · injection hbs with hbs; subst hbs; rfl
            · exact byteListToStreamCall?_plain hbs
          cases hs : (if p1.2 == WitnessIO.byteStreamTy then some (vE p1.1)
              else byteListToStreamCall? enums objByteList? p1.1 p1.2) with
          | some bsStream =>
            cases ho : findDigestWordsSpec enums resultTy with
            | some dw =>
              rcases dw with ⟨dOut, isObjs⟩
              simp only [hs, ho, Option.some.injEq] at h; subst h
              simp [letE, callE, isPlainExpr, isPlainList,
                hbsPlain _ hs, WitnessIO.isPlainExpr_fields8ToDigestWordsMixedExpr]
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
              · split at h
                · cases hf : finishStreamResult enums objByteList? resultTy
                      (callE "IxVMIO::read_info"
                        [chE, callE "IxVMIO::stream_to_addr32" [vE p2.1]]) with
                  | none => simp [hf] at h
                  | some body' =>
                    simp only [hf, Option.map_some, Option.some.injEq] at h; subst h
                    exact hwrap _ (finishStreamResult_plain
                      (by simp [callE, isPlainExpr, isPlainList, hch, vE]) hf)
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
              · split at h
                · cases hw : wrapScalarResult resultTy
                      (callE "IxVMIO::read_tag"
                        [chE, callE "IxVMIO::stream_to_addr32" [vE p2.1]]) with
                  | none => simp [hw] at h
                  | some out =>
                    simp only [hw, Option.map_some, Option.some.injEq] at h
                    subst h
                    exact hwrap _ (wrapScalarResult_plain hw
                      (by simp [callE, isPlainExpr, isPlainList, hch, vE]))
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
    | ixvmReadChannelWords =>
      simp only [compressionOpBody] at h
      cases hu : unwrapChannelWordsArgs enums params with
      | none => rw [hu] at h; cases h
      | some cww =>
        rcases cww with ⟨chE, wordEs, wrap⟩
        rw [hu] at h; dsimp only at h
        obtain ⟨hch, hws, hwrap⟩ := unwrapChannelWordsArgs_plain hu
        cases hf : finishStreamResult enums objByteList? resultTy
            (callE "IxVMIO::read_info_words" (chE :: wordEs)) with
        | none => rw [hf] at h; cases h
        | some body' =>
          rw [hf] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
          exact hwrap _ (finishStreamResult_plain (by simp [callE, isPlainExpr, isPlainList, hch, hws]) hf)
    | ixvmReadTagWords =>
      simp only [compressionOpBody] at h
      cases hu : unwrapChannelWordsArgs enums params with
      | none => rw [hu] at h; cases h
      | some cww =>
        rcases cww with ⟨chE, wordEs, wrap⟩
        rw [hu] at h; dsimp only at h
        obtain ⟨hch, hws, hwrap⟩ := unwrapChannelWordsArgs_plain hu
        cases hw : wrapScalarResult resultTy (callE "IxVMIO::read_tag_words" (chE :: wordEs)) with
        | none => rw [hw] at h; cases h
        | some out =>
          rw [hw] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
          exact hwrap _ (wrapScalarResult_plain hw (by simp [callE, isPlainExpr, isPlainList, hch, hws]))
    | ixvmReadAuthClaim =>
      simp only [compressionOpBody] at h
      split at h
      · cases hu : unwrapScalarParams params with
        | none => rw [hu] at h; cases h
        | some ew =>
          rcases ew with ⟨argEs, wrap⟩
          rw [hu] at h; dsimp only at h
          obtain ⟨hargs, hwrap⟩ := unwrapScalarParams_plain hu
          cases hf : finishStreamResult enums objByteList? resultTy (vE "_auth_s") with
          | none => rw [hf] at h; cases h
          | some out =>
            rw [hf] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
            exact hwrap _ (authStreamExpr_plain (by simp [callE, isPlainExpr, hargs]) hargs
              (finishStreamResult_plain (by simp [vE, isPlainExpr]) hf))
      · cases h
    | ixvmReadAuthChannel =>
      simp only [compressionOpBody] at h
      cases hu : unwrapChannelWordsArgs enums params with
      | none => rw [hu] at h; cases h
      | some cww =>
        rcases cww with ⟨chE, wordEs, wrap⟩
        rw [hu] at h; dsimp only at h
        obtain ⟨hch, hws, hwrap⟩ := unwrapChannelWordsArgs_plain hu
        cases hf : finishStreamResult enums objByteList? resultTy (vE "_auth_s") with
        | none => rw [hf] at h; cases h
        | some out =>
          rw [hf] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
          exact hwrap _ (authStreamExpr_plain (by simp [callE, isPlainExpr, isPlainList, hch, hws]) hws
            (finishStreamResult_plain (by simp [vE, isPlainExpr]) hf))
    | starkReadChannel | starkReadByteStream | kzgReadChannel | kzgSizedChannel =>
      simp only [compressionOpBody] at h
      split at h
      · injection h with h; subst h
        simp [callE, isPlainExpr, isPlainList_paramVars]
      · cases h

theorem isPlainExpr_lowerCompressionCall_mod (bindings : List CompressionBinding) (inlineOps : Bool)
    (nm : String) (targs : Option (List Lower.Ty)) (xs : List Expr) {xs' : List Expr}
    (ambientModulus? : Option Nat)
    (hxs : isPlainList xs' = true) :
    isPlainExpr (lowerCompressionCall bindings inlineOps nm targs xs xs' ambientModulus?) = true := by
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
              cases ambientModulus? with
              | none =>
                dsimp only
                cases he : compressionOpExpr (.field fop) rest' with
                | none => simp [Option.getD, isPlainExpr, isPlainList, hxs.1, hxs.2]
                | some e => exact compressionOp_plain he hxs.2
              | some p =>
                dsimp only
                split
                · cases he : compressionOpExpr (.field fop) rest' with
                  | none => simp [Option.getD, isPlainExpr, isPlainList, hxs.1, hxs.2]
                  | some e => exact compressionOp_plain he hxs.2
                · simp [isPlainExpr, isPlainList, hxs.1, hxs.2]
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

theorem isPlainExpr_lowerCompressionCall (bindings : List CompressionBinding) (inlineOps : Bool)
    (nm : String) (targs : Option (List Lower.Ty)) (xs : List Expr) {xs' : List Expr}
    (hxs : isPlainList xs' = true) :
    isPlainExpr (lowerCompressionCall bindings inlineOps nm targs xs xs') = true :=
  isPlainExpr_lowerCompressionCall_mod bindings inlineOps nm targs xs none hxs

mutual

theorem lowerCompressionExpr_plain_mod (bindings : List CompressionBinding) (inlineOps : Bool)
    (ambientModulus? : Option Nat) :
    ∀ (e : Expr), isPlainExpr e = true →
      isPlainExpr (lowerCompressionExpr bindings inlineOps e ambientModulus?) = true
  | .call nm targs xs, h =>
    isPlainExpr_lowerCompressionCall_mod bindings inlineOps nm targs xs ambientModulus?
      (lowerCompressionExprList_plain_mod bindings inlineOps ambientModulus? xs h)
  | .tuple xs, h | .array xs, h | .construct _ _ _ xs, h | .constructAs _ _ _ xs, h
  | .record _ xs, h | .update _ xs, h | .builtin _ xs, h =>
    lowerCompressionExprList_plain_mod bindings inlineOps ambientModulus? xs h
  | .repeat x _, h | .index x _, h | .slice x _ _, h | .member x _, h
  | .project x _, h | .store x, h | .load x, h | .hint _ x _, h | .neg x, h =>
    lowerCompressionExpr_plain_mod bindings inlineOps ambientModulus? x h
  | .binary _ x y, h | .letValue _ x y, h => by
    simp only [isPlainExpr, Bool.and_eq_true] at h
    simp only [lowerCompressionExpr, isPlainExpr,
      lowerCompressionExpr_plain_mod bindings inlineOps ambientModulus? x h.1,
      lowerCompressionExpr_plain_mod bindings inlineOps ambientModulus? y h.2,
      Bool.and_self]
  | .matchValue s arms, h => by
    simp only [isPlainExpr, Bool.and_eq_true] at h
    simp only [lowerCompressionExpr, isPlainExpr,
      lowerCompressionExpr_plain_mod bindings inlineOps ambientModulus? s h.1,
      lowerCompressionArms_plain_mod bindings inlineOps ambientModulus? arms h.2,
      Bool.and_self]
  | .literal _, _ | .var _, _ => rfl
  | .global _ _, h | .control _ _, h => by simp [isPlainExpr] at h

theorem lowerCompressionExprList_plain_mod (bindings : List CompressionBinding) (inlineOps : Bool)
    (ambientModulus? : Option Nat) :
    ∀ (xs : List Expr), isPlainList xs = true →
      isPlainList (lowerCompressionExprList bindings inlineOps xs ambientModulus?) = true
  | [], _ => rfl
  | x :: xs, h => by
    simp only [isPlainList, Bool.and_eq_true] at h
    simp only [lowerCompressionExprList, isPlainList,
      lowerCompressionExpr_plain_mod bindings inlineOps ambientModulus? x h.1,
      lowerCompressionExprList_plain_mod bindings inlineOps ambientModulus? xs h.2,
      Bool.and_self]

theorem lowerCompressionArms_plain_mod (bindings : List CompressionBinding) (inlineOps : Bool)
    (ambientModulus? : Option Nat) :
    ∀ (arms : List (Pat × Expr)), isPlainArms arms = true →
      isPlainArms (lowerCompressionArms bindings inlineOps arms ambientModulus?) = true
  | [], _ => rfl
  | (_, b) :: rest, h => by
    simp only [isPlainArms, Bool.and_eq_true] at h
    simp only [lowerCompressionArms, isPlainArms,
      lowerCompressionExpr_plain_mod bindings inlineOps ambientModulus? b h.1,
      lowerCompressionArms_plain_mod bindings inlineOps ambientModulus? rest h.2,
      Bool.and_self]

end

/-- `lowerCompressionExpr` preserves `Lower.isPlainExpr = true` on every expression. -/
theorem lowerCompressionExpr_plain (bindings : List CompressionBinding) (inlineOps : Bool) :
    ∀ (e : Expr), isPlainExpr e = true →
      isPlainExpr (lowerCompressionExpr bindings inlineOps e) = true :=
  lowerCompressionExpr_plain_mod bindings inlineOps none

theorem lowerCompressionExprList_plain (bindings : List CompressionBinding) (inlineOps : Bool) :
    ∀ (xs : List Expr), isPlainList xs = true →
      isPlainList (lowerCompressionExprList bindings inlineOps xs) = true :=
  lowerCompressionExprList_plain_mod bindings inlineOps none

theorem lowerCompressionArms_plain (bindings : List CompressionBinding) (inlineOps : Bool) :
    ∀ (arms : List (Pat × Expr)), isPlainArms arms = true →
      isPlainArms (lowerCompressionArms bindings inlineOps arms) = true :=
  lowerCompressionArms_plain_mod bindings inlineOps none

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

/-- `lowerCompressionFn` preserves `Lower.isPlainExpr = true` (including modulus-guarded mode). -/
theorem lowerCompressionFn_plain (bindings : List CompressionBinding) (inlineOps : Bool) {f : Fn}
    (enums : List Aiur.Generic.EnumDecl := [])
    (objByteList? : Option WitnessIO.DataByteListDesc := none)
    (hf : isPlainExpr f.body = true)
    (byteListAsStream : Bool := false)
    (ambientModulus? : Option Nat := none) :
    isPlainExpr (lowerCompressionFn bindings inlineOps f enums objByteList? byteListAsStream ambientModulus?).body = true := by
  unfold lowerCompressionFn
  cases bindings.find? (·.fnName == f.name) with
  | none => exact lowerCompressionExpr_plain_mod bindings inlineOps ambientModulus? f.body hf
  | some b =>
    dsimp only
    cases htp : f.typeParams.isEmpty with
    | true =>
      simp only
      cases ambientModulus? with
      | none =>
        dsimp only
        cases hbody : compressionOpBody b.op (if b.dropFirstParam then f.params.drop 1 else f.params)
            f.result enums objByteList? byteListAsStream with
        | some body' => exact compressionOpBody_plain hbody
        | none => exact lowerCompressionExpr_plain_mod bindings inlineOps none f.body hf
      | some p =>
        simp only [↓reduceIte]
        cases b.dropFirstParam with
        | true =>
          simp only [↓reduceIte]
          exact lowerCompressionExpr_plain_mod bindings inlineOps (some p) f.body hf
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases hbody : compressionOpBody b.op f.params f.result enums objByteList? byteListAsStream with
          | some body' => exact compressionOpBody_plain hbody
          | none => exact lowerCompressionExpr_plain_mod bindings inlineOps (some p) f.body hf
    | false =>
      exact lowerCompressionExpr_plain_mod bindings inlineOps ambientModulus? f.body hf

/-- `lowerCompressionOpsCoreWith` preserves `Lower.isPlainExpr = true` on every function body. -/
theorem lowerCompressionOpsCoreWith_plain (cfg : CompressionConfig) {fns : List Fn}
    (objBL : Option WitnessIO.DataByteListDesc) (byteListAsStream : Bool)
    (hfns : ∀ f ∈ fns, isPlainExpr f.body = true) :
    ∀ f ∈ lowerCompressionOpsCoreWith cfg fns objBL byteListAsStream, isPlainExpr f.body = true := by
  intro f hf
  unfold lowerCompressionOpsCoreWith at hf
  dsimp only at hf
  split at hf
  · exact hfns f hf
  · rcases List.mem_append.mp hf with hmap | hadapt
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hmap
      exact lowerCompressionFn_plain _ _ _ _ (hfns g hg) byteListAsStream
    · have hraw := mem_dedupFnsByName hadapt
      obtain ⟨g, _, hmem⟩ := List.mem_flatMap.mp hraw
      cases hfind : (cfg.bindings.filter (fun b => compressionOpEnabled cfg b.op)).find? (·.fnName == g.name) with
      | none => simp [hfind] at hmem
      | some b =>
        simp only [hfind] at hmem
        exact adaptersForFn_plain cfg.enums b g _ f hmem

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

theorem findDigestWordsSpec_nil (ty : Lower.Ty) :
    findDigestWordsSpec [] ty = none := by
  cases ty with
  | named _ args => cases args <;> rfl
  | _ => rfl

theorem findExtGlStructSpec_nil (ty : Lower.Ty) :
    findExtGlStructSpec [] ty = none := by
  cases ty with
  | named _ args => cases args <;> rfl
  | _ => rfl

theorem findU32StructSpec_nil (n : Nat) (ty : Lower.Ty) :
    findU32StructSpec [] n ty = none := by
  cases ty with
  | named _ args => cases args <;> rfl
  | _ => rfl

theorem findFieldWordsStructSpec_nil (n : Nat) (ty : Lower.Ty) :
    findFieldWordsStructSpec [] n ty = none := by
  cases ty with
  | named _ args => cases args <;> rfl
  | _ => rfl

theorem findDigestBytesStructSpec_nil (ty : Lower.Ty) :
    findDigestBytesStructSpec [] ty = none := by
  cases ty with
  | named _ args => cases args <;> rfl
  | _ => rfl

private theorem findLimbsByteListDesc_nil (ty : Lower.Ty) :
    findLimbsByteListDesc [] ty = none := by
  cases ty with
  | named _ args => cases args <;> rfl
  | _ => rfl

private theorem none_orElse_none {α : Type} :
    (none : Option α).orElse (fun _ => none) = none := rfl

private theorem byteListToStreamCall?_nil (bs : String) (bsTy : Lower.Ty) :
    byteListToStreamCall? [] none bs bsTy = none := by
  unfold byteListToStreamCall?
  rw [findDataByteListSpec_nil, findLimbsByteListDesc_nil]
  dsimp only
  split <;> rfl

private theorem byteListToStreamAdapters_nil (ty : Lower.Ty) :
    byteListToStreamAdapters [] none ty = [] := by
  unfold byteListToStreamAdapters
  rw [findDataByteListSpec_nil, findLimbsByteListDesc_nil]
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
      | compressInit | compress | mmcsCompress | packDigest => rfl
      | hash =>
        simp only [findDataByteListSpec_nil, Option.map_none]
        cases fnDef.params with
        | nil => rfl
        | cons _ ps =>
          cases ps with
          | nil => rfl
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
      | starkReadChannel | starkReadByteStream | kzgReadChannel | kzgSizedChannel
      | ixvmReadTagWords => rfl
      | ixvmReadClaim | ixvmReadStream | ixvmReadChannelWords
      | ixvmReadAuthClaim | ixvmReadAuthChannel => simp [findDataByteListSpec_nil]
      | ixvmReadChannel =>
        simp only [findDataByteListSpec_nil, Option.map_none]
        cases fnDef.params with
        | nil => rfl
        | cons _ ps =>
          cases ps with
          | nil => rfl
          | cons _ ps2 =>
            cases ps2 with
            | nil => rfl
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
      | compressInit | compress | mmcsCompress | packDigest => rfl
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
      | starkReadChannel | starkReadByteStream | kzgReadChannel | kzgSizedChannel
      | ixvmReadTagWords => rfl
      | ixvmReadClaim | ixvmReadAuthClaim =>
        dsimp only; split <;> simp [streamToByteListAdapters_nil]
      | ixvmReadChannelWords | ixvmReadAuthChannel =>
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
              split
              · split <;> simp [findDataByteListSpec_nil,
                  byteListToAddr32Adapters_nil, streamToByteListAdapters_nil]
              · rfl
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

private theorem mem_dedupFnsByName_inv :
    ∀ (seen : List String) (raw : List Fn) (a : Fn),
      a ∈ dedupFnsByName seen raw → a ∈ raw ∧ a.name ∉ seen
  | _, [], _, h => by simp [dedupFnsByName] at h
  | seen, f :: rest, a, h => by
    unfold dedupFnsByName at h
    cases hc : seen.contains f.name with
    | true =>
      simp only [hc, ↓reduceIte] at h
      obtain ⟨hm, hns⟩ := mem_dedupFnsByName_inv seen rest a h
      exact ⟨List.mem_cons_of_mem _ hm, hns⟩
    | false =>
      simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      rcases List.mem_cons.mp h with rfl | htl
      · refine ⟨List.mem_cons_self, fun hmem => ?_⟩
        have : seen.contains a.name = true := List.contains_iff_mem.mpr hmem
        rw [this] at hc; cases hc
      · obtain ⟨hm, hns⟩ := mem_dedupFnsByName_inv (f.name :: seen) rest a htl
        exact ⟨List.mem_cons_of_mem _ hm, fun hmem => hns (List.mem_cons_of_mem _ hmem)⟩

/-- Every adapter synthesized by `demandedAdapterFns` has a name disjoint from every function in `fns`. -/
theorem mem_demandedAdapterFns_not_mem_fns {enums : List Aiur.Generic.EnumDecl}
    {active : List CompressionBinding} {fns : List Fn}
    {objBL : Option WitnessIO.DataByteListDesc} {a : Fn}
    (ha : a ∈ demandedAdapterFns enums active fns objBL) :
    ∀ f ∈ fns, a.name ≠ f.name := by
  unfold demandedAdapterFns at ha
  intro f hf heq
  have hns := (mem_dedupFnsByName_inv (fns.map (·.name)) _ a ha).2
  exact hns (heq ▸ List.mem_map.mpr ⟨f, hf, rfl⟩)

private theorem dataByteListToStreamFnsOf_prefix (s : DataByteListSpec) {a : Fn}
    (ha : a ∈ dataByteListToStreamFnsOf s) :
    a.name.toList.take 6 = ['_', 'i', 'x', 'v', 'm', '_'] := by
  unfold dataByteListToStreamFnsOf at ha
  split at ha
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · simp [WitnessIO.objSpineToStreamFn, WitnessIO.objSpineToStreamName]
    · cases s.headIsObj <;>
        simp [WitnessIO.tailObjByteListToStreamFn, WitnessIO.tailObjByteListToStreamName]
  · split at ha
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; subst ha
      simp [WitnessIO.objByteListToStreamFn, WitnessIO.objByteListToStreamName]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; subst ha
      simp [WitnessIO.dataByteListToStreamFn, WitnessIO.dataByteListToStreamName]

private theorem streamToDataByteListFnsOf_prefix (s : DataByteListSpec) {a : Fn}
    (ha : a ∈ streamToDataByteListFnsOf s) :
    a.name.toList.take 6 = ['_', 'i', 'x', 'v', 'm', '_'] := by
  unfold streamToDataByteListFnsOf at ha
  split at ha
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · simp [WitnessIO.streamToObjSpineFn, WitnessIO.streamToObjSpineName]
    · cases s.headIsObj <;>
        simp [WitnessIO.streamToTailObjByteListFn, WitnessIO.streamToTailObjByteListName]
  · split at ha
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; subst ha
      simp [WitnessIO.streamToObjByteListFn, WitnessIO.streamToObjByteListName]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; subst ha
      simp [WitnessIO.streamToDataByteListFn, WitnessIO.streamToDataByteListName]

private theorem dataByteListToAddr32FnsOf_prefix (s : DataByteListSpec) {a : Fn}
    (ha : a ∈ dataByteListToAddr32FnsOf s) :
    a.name.toList.take 6 = ['_', 'i', 'x', 'v', 'm', '_'] := by
  unfold dataByteListToAddr32FnsOf at ha
  split at ha
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; subst ha
    cases s.headIsObj <;>
      simp [WitnessIO.tailObjByteListToAddr32Fn, WitnessIO.tailObjByteListToAddr32Name]
  · split at ha
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; subst ha
      simp [WitnessIO.objByteListToAddr32Fn, WitnessIO.objByteListToAddr32Name]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; subst ha
      simp [WitnessIO.dataByteListToAddr32Fn, WitnessIO.dataByteListToAddr32Name]

private theorem byteListToStreamAdapters_prefix (enums : List Aiur.Generic.EnumDecl)
    (objBL : Option WitnessIO.DataByteListDesc) (ty : Lower.Ty) {a : Fn}
    (ha : a ∈ byteListToStreamAdapters enums objBL ty) :
    a.name.toList.take 6 = ['_', 'i', 'x', 'v', 'm', '_'] := by
  unfold byteListToStreamAdapters at ha
  cases hf : findDataByteListSpec enums ty with
  | some s => rw [hf] at ha; exact dataByteListToStreamFnsOf_prefix s ha
  | none =>
    rw [hf] at ha; dsimp only at ha
    cases hl : findLimbsByteListDesc enums ty with
    | some dLimbs =>
      rw [hl] at ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; subst ha
      simp [limbsByteListToStreamFn, limbsByteListToStreamName]
    | none =>
      rw [hl] at ha; dsimp only at ha
      split at ha
      · cases objBL with
        | none => simp at ha
        | some dObj =>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; subst ha
          simp [WitnessIO.objSpineToStreamFn, WitnessIO.objSpineToStreamName]
      · simp at ha

private theorem byteListToAddr32Adapters_prefix (enums : List Aiur.Generic.EnumDecl)
    (objBL : Option WitnessIO.DataByteListDesc) (ty : Lower.Ty) {a : Fn}
    (ha : a ∈ byteListToAddr32Adapters enums objBL ty) :
    a.name.toList.take 6 = ['_', 'i', 'x', 'v', 'm', '_'] := by
  unfold byteListToAddr32Adapters at ha
  cases hf : findDataByteListSpec enums ty with
  | some s => rw [hf] at ha; exact dataByteListToAddr32FnsOf_prefix s ha
  | none =>
    rw [hf] at ha; dsimp only at ha
    split at ha
    · cases objBL with
      | none => simp at ha
      | some dObj =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; subst ha
        simp [WitnessIO.objSpineToAddr32Fn, WitnessIO.objSpineToAddr32Name]
    · simp at ha

private theorem streamToByteListAdapters_prefix (enums : List Aiur.Generic.EnumDecl)
    (objBL : Option WitnessIO.DataByteListDesc) (ty : Lower.Ty) {a : Fn}
    (ha : a ∈ streamToByteListAdapters enums objBL ty) :
    a.name.toList.take 6 = ['_', 'i', 'x', 'v', 'm', '_'] := by
  unfold streamToByteListAdapters at ha
  cases hf : findDataByteListSpec enums ty with
  | some s => rw [hf] at ha; exact streamToDataByteListFnsOf_prefix s ha
  | none =>
    rw [hf] at ha; dsimp only at ha
    split at ha
    · cases objBL with
      | none => simp at ha
      | some dObj =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; subst ha
        simp [WitnessIO.streamToObjSpineFn, WitnessIO.streamToObjSpineName]
    · simp at ha

private theorem adaptersForFn_prefix (enums : List Aiur.Generic.EnumDecl)
    (b : CompressionBinding) (f : Fn) (objBL : Option WitnessIO.DataByteListDesc) {a : Fn}
    (ha : a ∈ adaptersForFn enums b f objBL) :
    a.name.toList.take 6 = ['_', 'i', 'x', 'v', 'm', '_'] := by
  unfold adaptersForFn at ha
  split at ha
  · simp at ha
  · generalize (if b.dropFirstParam then f.params.drop 1 else f.params) = opParams at ha
    cases hop : b.op with
    | field _ | goldilocks _ => simp [hop] at ha
    | blake3 bop =>
      simp only [hop] at ha
      cases bop with
      | compressInit | compress | mmcsCompress | packDigest => simp at ha
      | hash =>
        dsimp only at ha
        split at ha
        · split at ha
          · exact byteListToStreamAdapters_prefix _ _ _ ha
          · simp at ha
        · simp at ha
      | hashWords =>
        dsimp only at ha
        split at ha
        · split at ha
          · exact byteListToStreamAdapters_prefix _ _ _ ha
          · simp at ha
        · simp at ha
    | witness wop =>
      simp only [hop] at ha
      cases wop with
      | starkReadChannel | starkReadByteStream | kzgReadChannel | kzgSizedChannel
      | ixvmReadTagWords => simp at ha
      | ixvmReadClaim | ixvmReadAuthClaim =>
        dsimp only at ha
        split at ha
        · exact streamToByteListAdapters_prefix _ _ _ ha
        · simp at ha
      | ixvmReadChannel =>
        dsimp only at ha
        split at ha
        · split at ha
          · split at ha
            · exact streamToByteListAdapters_prefix _ _ _ ha
            · split at ha
              · rcases List.mem_append.mp ha with h1 | h2
                · exact byteListToAddr32Adapters_prefix _ _ _ h1
                · exact streamToByteListAdapters_prefix _ _ _ h2
              · simp at ha
          · simp at ha
        · simp at ha
      | ixvmReadTag =>
        dsimp only at ha
        split at ha
        · split at ha
          · exact byteListToAddr32Adapters_prefix _ _ _ ha
          · simp at ha
        · simp at ha
      | ixvmReadStream =>
        dsimp only at ha
        split at ha
        · split at ha
          · exact streamToByteListAdapters_prefix _ _ _ ha
          · simp at ha
        · simp at ha
      | ixvmReadChannelWords | ixvmReadAuthChannel =>
        dsimp only at ha
        split at ha
        · exact streamToByteListAdapters_prefix _ _ _ ha
        · simp at ha

/-- Every adapter synthesized by `demandedAdapterFns` has name prefixed by `"_ixvm_"`. -/
theorem mem_demandedAdapterFns_prefix {enums : List Aiur.Generic.EnumDecl}
    {active : List CompressionBinding} {fns : List Fn}
    {objBL : Option WitnessIO.DataByteListDesc} {a : Fn}
    (ha : a ∈ demandedAdapterFns enums active fns objBL) :
    a.name.toList.take 6 = ['_', 'i', 'x', 'v', 'm', '_'] := by
  unfold demandedAdapterFns at ha
  have hraw := (mem_dedupFnsByName_inv (fns.map (·.name)) _ a ha).1
  obtain ⟨f, _, hf⟩ := List.mem_flatMap.mp hraw
  cases hfind : active.find? (·.fnName == f.name) with
  | none => rw [hfind] at hf; simp at hf
  | some b => rw [hfind] at hf; exact adaptersForFn_prefix enums b f objBL hf

/-- No `Lower.entryName i` (`"main<i>"`) can ever collide with an adapter synthesized
by `demandedAdapterFns` (all adapters start with `"_ixvm_"`). -/
theorem entryName_ne_demandedAdapter {enums : List Aiur.Generic.EnumDecl}
    {active : List CompressionBinding} {fns : List Fn}
    {objBL : Option WitnessIO.DataByteListDesc} (i : Nat) {a : Fn}
    (ha : a ∈ demandedAdapterFns enums active fns objBL) :
    Lower.qualified a.name ≠ Lower.qualified (Lower.entryName i) := by
  intro heq
  have h1 := mem_demandedAdapterFns_prefix ha
  have hnm : a.name = Lower.entryName i := by
    have hchars := congrArg String.toList heq
    simp only [Lower.qualified, Lower.moduleName, String.toList_append] at hchars
    have htl := List.append_cancel_left hchars
    exact String.ext_iff.mpr htl
  rw [hnm] at h1
  unfold Lower.entryName at h1
  simp only [String.toList_ofList, List.take_succ_cons] at h1
  cases h1

/-- For non-enum-dependent compression ops (`.field`, `.goldilocks`, `.blake3` non-hash,
non-IxVM `.witness`), `compressionOpBody` is completely independent of `enums`, `objBL`,
and `byteListAsStream`. -/
theorem compressionOpBody_field_indep (fop : FieldOp) (params : List (String × Lower.Ty))
    (resultTy : Lower.Ty) (enums : List Aiur.Generic.EnumDecl)
    (objBL : Option WitnessIO.DataByteListDesc) (bAsS : Bool) :
    compressionOpBody (.field fop) params resultTy enums objBL bAsS =
      compressionOpBody (.field fop) params resultTy [] none false := rfl

theorem compressionOpBody_goldilocks_base_indep {gop : GoldilocksOp} (hbase : gop.isExt = false)
    (hnotU64 : gop ≠ .toU64Bytes)
    (params : List (String × Lower.Ty))
    (resultTy : Lower.Ty) (enums : List Aiur.Generic.EnumDecl)
    (objBL : Option WitnessIO.DataByteListDesc) (bAsS : Bool) :
    compressionOpBody (.goldilocks gop) params resultTy enums objBL bAsS =
      compressionOpBody (.goldilocks gop) params resultTy [] none false := by
  have hne : (gop == .toU64Bytes) = false := by
    cases gop with
    | toU64Bytes => exact absurd rfl hnotU64
    | _ => rfl
  simp [compressionOpBody, hne, hbase]

theorem compressionOpBody_goldilocks_toU64Bytes_nil (params : List (String × Lower.Ty))
    (resultTy : Lower.Ty) :
    compressionOpBody (.goldilocks .toU64Bytes) params resultTy [] none false = none := by
  have hbeq : (GoldilocksOp.toU64Bytes == .toU64Bytes) = true := rfl
  rcases params with _ | ⟨⟨_, _⟩, _ | _⟩ <;> simp [compressionOpBody, hbeq, findDigestWordsSpec_nil]

theorem compressionOpBody_blake3_nonHash_indep {bop : Blake3Op}
    (hneH : bop ≠ .hash) (hneHW : bop ≠ .hashWords) (hneC : bop ≠ .compress)
    (hneM : bop ≠ .mmcsCompress)
    (params : List (String × Lower.Ty)) (resultTy : Lower.Ty)
    (enums : List Aiur.Generic.EnumDecl) (objBL : Option WitnessIO.DataByteListDesc) (bAsS : Bool) :
    compressionOpBody (.blake3 bop) params resultTy enums objBL bAsS =
      compressionOpBody (.blake3 bop) params resultTy [] none false := by
  cases bop with
  | hash => exact absurd rfl hneH
  | hashWords => exact absurd rfl hneHW
  | compress => exact absurd rfl hneC
  | mmcsCompress => exact absurd rfl hneM
  | compressInit | packDigest => rfl

theorem compressionOpBody_blake3_compress_nil (params : List (String × Lower.Ty))
    (resultTy : Lower.Ty) :
    compressionOpBody (.blake3 .compress) params resultTy [] none false = none := by
  rcases params with _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _ | _⟩⟩⟩⟩⟩⟩
  all_goals try rfl
  simp only [compressionOpBody, findU32StructSpec_nil, findFieldWordsStructSpec_nil,
    findDigestWordsSpec_nil]
  split
  · rfl
  · split <;> rfl

theorem compressionOpBody_blake3_mmcsCompress_nil (params : List (String × Lower.Ty))
    (resultTy : Lower.Ty) :
    compressionOpBody (.blake3 .mmcsCompress) params resultTy [] none false = none := by
  rcases params with _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _ | _⟩⟩
  all_goals try rfl
  simp only [compressionOpBody, findDigestBytesStructSpec_nil]

theorem compressionOpBody_witness_nonIxvm_indep {wop : WitnessOp} (hnotIx : wop.isIxvm = false)
    (params : List (String × Lower.Ty)) (resultTy : Lower.Ty)
    (enums : List Aiur.Generic.EnumDecl) (objBL : Option WitnessIO.DataByteListDesc) (bAsS : Bool) :
    compressionOpBody (.witness wop) params resultTy enums objBL bAsS =
      compressionOpBody (.witness wop) params resultTy [] none false := by
  cases wop <;> simp [WitnessOp.isIxvm] at hnotIx <;> rfl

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
only the exact `Bytes::Stream → [UInt32::U32; 8]` signature to `Blake3::hash`. -/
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
      simp only [compressionOpBody, findDataByteListSpec_nil, findU32StructSpec_nil,
        findDigestWordsSpec_nil, none_orElse_none, Option.map_none, byteListToStreamCall?_nil,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
      cases hst : (bsTy == WitnessIO.byteStreamTy) <;>
        simp only [hst, Bool.false_eq_true, ↓reduceIte, Bool.true_and, Bool.false_and] at h
      · cases h
      · split at h
        · injection h with he; exact ⟨rfl, he.symm⟩
        · cases h

private theorem firstNilArm_plain {d : WitnessIO.DataByteListDesc} :
    ∀ {arms : List (Pat × Expr)} {e : Expr},
      isPlainArms arms = true → firstNilArm d arms = some e → isPlainExpr e = true
  | [], _, _, h => by simp [firstNilArm] at h
  | (p, b) :: rest, e, hp, h => by
    simp only [isPlainArms, Bool.and_eq_true] at hp
    unfold firstNilArm at h
    split at h
    · injection h with h; subst h; exact hp.1
    · exact firstNilArm_plain hp.2 h

private theorem firstConsArm_plain {d : WitnessIO.DataByteListDesc} :
    ∀ {arms : List (Pat × Expr)} {p0 p1 : Pat} {e : Expr},
      isPlainArms arms = true → firstConsArm d arms = some (p0, p1, e) → isPlainExpr e = true
  | [], _, _, _, _, h => by simp [firstConsArm] at h
  | (p, b) :: rest, p0, p1, e, hp, h => by
    simp only [isPlainArms, Bool.and_eq_true] at hp
    unfold firstConsArm at h
    cases hm : matchConsArmPat d p with
    | some pp =>
      rw [hm] at h; rcases pp with ⟨q0, q1⟩
      injection h with h; injection h with _ h; injection h with _ h
      subst h; exact hp.1
    | none =>
      rw [hm] at h; exact firstConsArm_plain hp.2 h

theorem wrapConsPat_plain (p0 p1 : Pat) (useLM : Bool) (bNm rNm : String) {body' : Expr}
    (h : isPlainExpr body' = true) :
    isPlainExpr (wrapConsPat p0 p1 useLM bNm rNm body') = true := by
  unfold wrapConsPat
  have h1 : isPlainExpr (match p1 with
      | .bind q1 => if useLM then body' else letE q1 (.store (vE rNm)) body'
      | _ => body') = true := by
    cases p1 <;> first | exact h | (dsimp only; split <;> simp [letE, vE, isPlainExpr, h])
  cases p0 with
  | bind q0 =>
    dsimp only
    generalize (match p1 with
      | .bind q1 => if useLM then body' else letE q1 (.store (vE rNm)) body'
      | _ => body') = b1 at h1 ⊢
    cases b1 with
    | var x =>
      dsimp only; split <;> simp [letE, vE, isPlainExpr]
    | _ => exact (Bool.and_eq_true _ _).mpr ⟨rfl, h1⟩
  | _ => exact h1

mutual

/-- `rewriteByteListExpr` preserves `Lower.isPlainExpr = true` and advances the counter monotonically. -/
theorem rewriteByteListExpr_plain (d : WitnessIO.DataByteListDesc)
    (stepped : List (String × String × String))
    (loadMap : List (String × String)) (c : Nat) :
    ∀ (e : Expr), isPlainExpr e = true →
      isPlainExpr (rewriteByteListExpr d stepped loadMap c e).1 = true ∧
      c ≤ (rewriteByteListExpr d stepped loadMap c e).2
  | .literal n, _ => by simp [rewriteByteListExpr, isPlainExpr]
  | .var x, _ => by simp [rewriteByteListExpr, isPlainExpr]
  | .global _ _, h => by simp [isPlainExpr] at h
  | .control _ _, h => by simp [isPlainExpr] at h
  | .load e, h => by
    simp only [isPlainExpr] at h
    by_cases hV : ∃ x, e = .var x
    · obtain ⟨x, rfl⟩ := hV
      rw [rewriteByteListExpr]
      cases loadMap.lookup x <;> exact ⟨rfl, Nat.le_refl _⟩
    · rw [rewriteByteListExpr_load_nonVar d stepped loadMap c (fun x hx => hV ⟨x, hx⟩)]
      have ih := rewriteByteListExpr_plain d stepped loadMap c e h
      exact ⟨by simp [isPlainExpr, ih.1], ih.2⟩
  | .construct nm targs ctor xs, h => by
    simp only [isPlainExpr] at h
    suffices ∀ res, res = rewriteByteListExpr d stepped loadMap c (.construct nm targs ctor xs) →
        isPlainExpr res.1 = true ∧ c ≤ res.2 from this _ rfl
    intro res hr
    rw [rewriteByteListExpr.eq_def] at hr; dsimp only at hr
    split at hr
    · split at hr
      · subst hr; exact ⟨rfl, Nat.le_refl _⟩
      · split at hr
        · split at hr
          · rename_i eB eT _
            subst hr
            simp only [isPlainList, isPlainExpr, Bool.and_true, Bool.and_eq_true] at h
            have ih1 := rewriteByteListExpr_plain d stepped loadMap c eB h.1
            have ih2 := rewriteByteListExpr_plain d stepped loadMap
              (rewriteByteListExpr d stepped loadMap c eB).2 eT h.2
            exact ⟨by simp [callE, isPlainExpr, isPlainList, ih1.1, ih2.1],
              Nat.le_trans ih1.2 ih2.2⟩
          · rename_i eB eTailPtr _ _
            subst hr
            simp only [isPlainList, Bool.and_true, Bool.and_eq_true] at h
            have ih1 := rewriteByteListExpr_plain d stepped loadMap c eB h.1
            have ih2 := rewriteByteListExpr_plain d stepped loadMap
              (rewriteByteListExpr d stepped loadMap c eB).2 eTailPtr h.2
            exact ⟨by simp [callE, isPlainExpr, isPlainList, ih1.1, ih2.1],
              Nat.le_trans ih1.2 ih2.2⟩
          · subst hr
            have ih := rewriteByteListExprList_plain d stepped loadMap c _ h
            exact ⟨by simp [isPlainExpr, ih.1], ih.2⟩
        · subst hr
          have ih := rewriteByteListExprList_plain d stepped loadMap c xs h
          exact ⟨by simp [isPlainExpr, ih.1], ih.2⟩
    · subst hr
      have ih := rewriteByteListExprList_plain d stepped loadMap c xs h
      exact ⟨by simp [isPlainExpr, ih.1], ih.2⟩
  | .matchValue scrut arms, h => by
    simp only [isPlainExpr, Bool.and_eq_true] at h
    cases hBL : armsMatchByteList d arms with
    | false =>
      rw [rewriteByteListExpr_matchValue_false d stepped loadMap c hBL]
      have ihS := rewriteByteListExpr_plain d stepped loadMap c scrut h.1
      have ihA := rewriteByteListArms_plain d stepped loadMap
        (rewriteByteListExpr d stepped loadMap c scrut).2 arms h.2
      exact ⟨by simp [isPlainExpr, ihS.1, ihA.1], Nat.le_trans ihS.2 ihA.2⟩
    | true =>
      cases hNil : firstNilArm d arms with
      | some eNil =>
        cases hCons : firstConsArm d arms with
        | some pCons =>
          rcases pCons with ⟨p0, p1, eCons⟩
          rw [rewriteByteListExpr_matchValue_some_some d stepped loadMap c hBL hNil hCons]
          have ihS := rewriteByteListExpr_plain d stepped loadMap c scrut h.1
          have ihN := rewriteByteListExpr_plain d stepped loadMap
            ((rewriteByteListExpr d stepped loadMap c scrut).2 + 1) eNil
            (firstNilArm_plain h.2 hNil)
          have ihC := fun s l => rewriteByteListExpr_plain d s l
            (rewriteByteListExpr d stepped loadMap
              ((rewriteByteListExpr d stepped loadMap c scrut).2 + 1) eNil).2 eCons
            (firstConsArm_plain h.2 hCons)
          refine ⟨?_, Nat.le_trans ihS.2 (Nat.le_trans (Nat.le_succ _) (Nat.le_trans ihN.2 (ihC _ _).2))⟩
          simp only [isPlainExpr, callE, isPlainList, Lower.matchE, vE, isPlainArms,
            Bool.and_true, Bool.true_and, Bool.and_eq_true]
          exact ⟨ihS.1, ihN.1, wrapConsPat_plain _ _ _ _ _ (ihC _ _).1⟩
        | none =>
          rw [rewriteByteListExpr_matchValue_some_none d stepped loadMap c hBL hNil hCons]
          have ihS := rewriteByteListExpr_plain d stepped loadMap c scrut h.1
          have ihN := rewriteByteListExpr_plain d stepped loadMap
            ((rewriteByteListExpr d stepped loadMap c scrut).2 + 1) eNil
            (firstNilArm_plain h.2 hNil)
          refine ⟨?_, Nat.le_trans ihS.2 (Nat.le_trans (Nat.le_succ _) ihN.2)⟩
          simp only [isPlainExpr, callE, isPlainList, Lower.seqE, vE, litE,
            Bool.and_true, Bool.true_and, Bool.and_eq_true]
          exact ⟨ihS.1, ihN.1⟩
      | none =>
        cases hCons : firstConsArm d arms with
        | some pCons =>
          rcases pCons with ⟨p0, p1, eCons⟩
          rw [rewriteByteListExpr_matchValue_none_some d stepped loadMap c hBL hNil hCons]
          cases lookupSteppedScrut stepped scrut with
          | some pair =>
            rcases pair with ⟨bNm, rNm⟩
            have ihC := fun s l => rewriteByteListExpr_plain d s l c eCons (firstConsArm_plain h.2 hCons)
            exact ⟨wrapConsPat_plain _ _ _ _ _ (ihC _ _).1, (ihC _ _).2⟩
          | none =>
            have ihS := rewriteByteListExpr_plain d stepped loadMap c scrut h.1
            have ihC := fun s l => rewriteByteListExpr_plain d s l
              ((rewriteByteListExpr d stepped loadMap c scrut).2 + 1) eCons
              (firstConsArm_plain h.2 hCons)
            refine ⟨?_, Nat.le_trans ihS.2 (Nat.le_trans (Nat.le_succ _) (ihC _ _).2)⟩
            simp only [isPlainExpr, callE, isPlainList, Lower.seqE, vE, litE,
              Bool.and_true, Bool.true_and, Bool.and_eq_true]
            exact ⟨ihS.1, wrapConsPat_plain _ _ _ _ _ (ihC _ _).1⟩
        | none =>
          rw [rewriteByteListExpr_matchValue_none_none d stepped loadMap c hBL hNil hCons]
          have ihS := rewriteByteListExpr_plain d stepped loadMap c scrut h.1
          have ihA := rewriteByteListArms_plain d stepped loadMap
            (rewriteByteListExpr d stepped loadMap c scrut).2 arms h.2
          exact ⟨by simp [isPlainExpr, ihS.1, ihA.1], Nat.le_trans ihS.2 ihA.2⟩
  | .letValue p val body, h => by
    simp only [isPlainExpr, Bool.and_eq_true] at h
    rw [rewriteByteListExpr]
    have ih1 := rewriteByteListExpr_plain d stepped loadMap c val h.1
    have ih2 := rewriteByteListExpr_plain d (dropBoundStepped p.bindingNames stepped)
      (dropBoundLoadMap p.bindingNames loadMap)
      (rewriteByteListExpr d stepped loadMap c val).2 body h.2
    exact ⟨by simp [isPlainExpr, ih1.1, ih2.1], Nat.le_trans ih1.2 ih2.2⟩
  | .tuple xs, h | .array xs, h | .constructAs _ _ _ xs, h
  | .record _ xs, h | .update _ xs, h | .builtin _ xs, h | .call _ _ xs, h => by
    simp only [isPlainExpr] at h
    rw [rewriteByteListExpr]
    have ih := rewriteByteListExprList_plain d stepped loadMap c xs h
    exact ⟨by simp [isPlainExpr, ih.1], ih.2⟩
  | .repeat x _, h | .index x _, h | .slice x _ _, h | .member x _, h
  | .project x _, h | .store x, h | .hint _ x _, h | .neg x, h => by
    simp only [isPlainExpr] at h
    rw [rewriteByteListExpr]
    have ih := rewriteByteListExpr_plain d stepped loadMap c x h
    exact ⟨by simp [isPlainExpr, ih.1], ih.2⟩
  | .binary _ l r, h => by
    simp only [isPlainExpr, Bool.and_eq_true] at h
    rw [rewriteByteListExpr]
    have ih1 := rewriteByteListExpr_plain d stepped loadMap c l h.1
    have ih2 := rewriteByteListExpr_plain d stepped loadMap
      (rewriteByteListExpr d stepped loadMap c l).2 r h.2
    exact ⟨by simp [isPlainExpr, ih1.1, ih2.1], Nat.le_trans ih1.2 ih2.2⟩
termination_by e _ => sizeOf e
decreasing_by
  all_goals try subst_vars
  all_goals simp_wf
  all_goals first
    | omega
    | (have := sizeOf_firstNilArm_lt ‹firstNilArm _ _ = some _›; omega)
    | (have := sizeOf_firstConsArm_lt ‹firstConsArm _ _ = some _›; omega)

theorem rewriteByteListExprList_plain (d : WitnessIO.DataByteListDesc)
    (stepped : List (String × String × String))
    (loadMap : List (String × String)) (c : Nat) :
    ∀ (xs : List Expr), isPlainList xs = true →
      isPlainList (rewriteByteListExprList d stepped loadMap c xs).1 = true ∧
      c ≤ (rewriteByteListExprList d stepped loadMap c xs).2
  | [], _ => by simp [rewriteByteListExprList, isPlainList]
  | x :: xs, h => by
    simp only [isPlainList, Bool.and_eq_true] at h
    rw [rewriteByteListExprList]
    have ih1 := rewriteByteListExpr_plain d stepped loadMap c x h.1
    have ih2 := rewriteByteListExprList_plain d stepped loadMap
      (rewriteByteListExpr d stepped loadMap c x).2 xs h.2
    exact ⟨by simp [isPlainList, ih1.1, ih2.1], Nat.le_trans ih1.2 ih2.2⟩
termination_by xs _ => sizeOf xs

theorem rewriteByteListArms_plain (d : WitnessIO.DataByteListDesc)
    (stepped : List (String × String × String))
    (loadMap : List (String × String)) (c : Nat) :
    ∀ (arms : List (Pat × Expr)), isPlainArms arms = true →
      isPlainArms (rewriteByteListArms d stepped loadMap c arms).1 = true ∧
      c ≤ (rewriteByteListArms d stepped loadMap c arms).2
  | [], _ => by simp [rewriteByteListArms, isPlainArms]
  | (p, b) :: rest, h => by
    simp only [isPlainArms, Bool.and_eq_true] at h
    rw [rewriteByteListArms]
    have ih1 := rewriteByteListExpr_plain d (dropBoundStepped p.bindingNames stepped)
      (dropBoundLoadMap p.bindingNames loadMap) c b h.1
    have ih2 := rewriteByteListArms_plain d stepped loadMap
      (rewriteByteListExpr d (dropBoundStepped p.bindingNames stepped)
        (dropBoundLoadMap p.bindingNames loadMap) c b).2 rest h.2
    exact ⟨by simp [isPlainArms, ih1.1, ih2.1], Nat.le_trans ih1.2 ih2.2⟩
termination_by arms _ => sizeOf arms

end

/-- `rewriteByteListProgram` preserves `Lower.isPlainExpr = true` on every function body. -/
theorem rewriteByteListProgram_plain (d : WitnessIO.DataByteListDesc)
    {prog : Aiur.Generic.Program Nat}
    (hfns : ∀ f ∈ prog.functions, isPlainExpr f.body = true) :
    ∀ f ∈ (rewriteByteListProgram d prog).functions, isPlainExpr f.body = true := by
  intro f hf
  simp only [rewriteByteListProgram, List.mem_map] at hf
  obtain ⟨g, hg, rfl⟩ := hf
  exact (rewriteByteListExpr_plain d [] [] 0 g.body (hfns g hg)).1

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

/-- Compile-time Goldilocks smoke check verifying that `lowerCompressionProgram` eliminates
pure `ByteList` (`D5`) directly to `Bytes::Stream` (zero `_ixvm_*` copy adapters), elaborates
cleanly through `Aiur.Modules.prepare`, and passes both `World.checkFunctions` and
`WitnessIO.checkIxvmIOFunctions`. -/
def smokeCheckZeroCopyByteList (_ : Unit) : String :=
  let d5Ty : Lower.Ty := .named "D5" []
  let p8Ty : Lower.Ty := .named "ParseU8" []
  let dwTy : Lower.Ty := .named "DW" []
  let enums : List Aiur.Generic.EnumDecl :=
    [ { name := "D5"
        constructors :=
          [ { name := "Nil", fields := [] }
          , { name := "Cons", fields := [.field, .ptr d5Ty] } ] }
    , { name := "ParseU8"
        constructors := [{ name := "mk", fields := [.field, .field, d5Ty] }] }
    , { name := "DW"
        constructors := [{ name := "mk", fields := List.replicate 8 .field }] } ]
  let chParams : List (String × Lower.Ty) :=
    [("ch", .field), ("w0", .field), ("w1", .field), ("w2", .field), ("w3", .field),
     ("w4", .field), ("w5", .field), ("w6", .field), ("w7", .field)]
  let fns : List Fn :=
    [ { name := "io_auth_ch", params := chParams, result := d5Ty, isInline := false
        body := .construct "D5" (some []) "Nil" [] }
    , { name := "b3_words", params := [("bs", d5Ty)], result := dwTy, isInline := false
        body := .construct "DW" (some []) "mk" (List.replicate 8 (litE 0)) }
    , { name := "b3_hash", params := [("bs", d5Ty)], result := d5Ty, isInline := false
        body := vE "bs" }
    , { name := "parse_u8", params := [("s", d5Ty)], result := p8Ty, isInline := false
        body := Lower.matchE (vE "s")
          [ (.construct (.named "D5" []) "Nil" [],
             .construct "ParseU8" (some []) "mk" [litE 0, litE 0, .construct "D5" (some []) "Nil" []])
          , (.construct (.named "D5" []) "Cons" [.wildcard, .wildcard],
             letE "b" (Lower.matchE (vE "s")
               [(.construct (.named "D5" []) "Cons" [.bind "q0", .wildcard], vE "q0")]) <|
             letE "r" (Lower.matchE (vE "s")
               [(.construct (.named "D5" []) "Cons" [.wildcard, .bind "q1"], .load (vE "q1"))]) <|
             .construct "ParseU8" (some []) "mk" [litE 1, vE "b", vE "r"]) ] }
    , { name := "guess_dw", params := [("x", .field)], result := dwTy, isInline := false
        body := .hint dwTy (vE "x") "ixcc.guess.dw" }
    , { name := "main0", params := chParams, result := .field, isInline := false
        body :=
          letE "s0" (callE "io_auth_ch" (chParams.map fun p => vE p.1)) <|
          letE "s1" (.construct "D5" (some []) "Cons" [litE 7, .store (vE "s0")]) <|
          letE "p" (callE "parse_u8" [vE "s1"]) <|
          letE "h1" (callE "b3_hash" [vE "s0"]) <|
          letE "dw" (callE "b3_words" [vE "h1"]) <|
          letE "gw" (callE "guess_dw" [litE 0]) <|
          Lower.matchE (vE "p")
            [(.construct (.named "ParseU8" []) "mk" [.bind "ok", .bind "b", .wildcard],
              Lower.matchE (vE "dw")
                [(.construct (.named "DW" []) "mk" [.bind "d0", .wildcard, .wildcard, .wildcard,
                    .wildcard, .wildcard, .wildcard, .wildcard],
                  Lower.matchE (vE "gw")
                    [(.construct (.named "DW" []) "mk" [.bind "g0", .wildcard, .wildcard, .wildcard,
                        .wildcard, .wildcard, .wildcard, .wildcard],
                      Lower.addE (vE "ok") (Lower.addE (vE "b") (Lower.addE (vE "d0") (vE "g0"))))])])] } ]
  let lp0 : LoweredProgram :=
    { program := { functions := fns, enums := enums }
      tier := .u64
      exportReps := [.nat Lower.natLimit]
      demand := {}
      cert := default }
  let cfg : CompressionConfig :=
    { bindings :=
        [ { fnName := "io_auth_ch", op := .witness .ixvmReadAuthChannel, canInline := false }
        , { fnName := "b3_words", op := .blake3 .hashWords, canInline := false }
        , { fnName := "b3_hash", op := .blake3 .hash, canInline := false } ]
      enums := enums
      enableBlake3 := true
      enableWitnessIO := true }
  let lp1 := lowerCompressionProgram cfg lp0
  if !lp1.program.enums.all (·.name != "D5") then "fail: D5_not_eliminated"
  else if !lp1.program.functions.all (fun f => !f.name.startsWith "_ixvm_") then "fail: copy_adapter_emitted"
  else
    let progMod : Aiur.Modules.Program Nat :=
      { modules := [{ name := moduleName, body := .definitions { program := lp1.program } }] }
    let modProg : Aiur.Modules.Program Aiur.Library.U32.Goldilocks.F :=
      ((((((((Aiur.Library.U8.templates.append Aiur.Library.U32.declarations).append
          Aiur.Library.U64.declarations).append
          Aiur.Library.List.declarations).append
          Aiur.Library.Field.declarations).append
          Aiur.Library.Bytes.declarations).append
          Aiur.Library.Blake3.declarations).append
          WitnessIO.ixvmIOModule).append progMod).toField _
    match Aiur.Modules.prepare modProg ["Prog::main0"] with
    | .error e => s!"prepare_error: {e}"
    | .ok prep =>
      let s := prep.environment.source
      if !World.checkFunctions s lp1.program then
        s!"fail: checkFunctions {reprStr (World.failing s lp1.program)}"
      else if !WitnessIO.checkIxvmIOFunctions s then "fail: checkIxvmIOFunctions"
      else "ok"

#guard smokeCheckZeroCopyByteList () == "ok"

/-! ### Soundness Regression & Negative-Control `#guard` Checks (`S5-06`, `S5-14`) -/

-- 1. Guarded `dropFirstParam` rejects non-matching/dynamic moduli at call sites & bodies.
#guard lowerCompressionCall
    [{ fnName := "addMod", op := .field .add, dropFirstParam := true, canInline := true }]
    true "addMod" (some []) [litE 97, vE "a", vE "b"] [litE 97, vE "a", vE "b"]
    (some FieldLower.goldilocksModulus) ==
  callE "addMod" [litE 97, vE "a", vE "b"]
#guard lowerCompressionCall
    [{ fnName := "addMod", op := .field .add, dropFirstParam := true, canInline := true }]
    true "addMod" (some []) [litE FieldLower.goldilocksModulus, vE "a", vE "b"]
    [litE FieldLower.goldilocksModulus, vE "a", vE "b"]
    (some FieldLower.goldilocksModulus) ==
  FieldLower.fieldAddE (vE "a") (vE "b")
#guard (lowerCompressionFn
    [{ fnName := "addMod", op := .field .add, dropFirstParam := true, canInline := true }]
    true
    { name := "addMod", params := [("m", .field), ("a", .field), ("b", .field)],
      result := .field, body := vE "m" }
    [] none false (some FieldLower.goldilocksModulus)).body == vE "m"

-- 2. Bare `Blake3::hash` return-type check: rejects `Bytes::Stream → Bytes::Stream` when
-- `byteListAsStream = false`, accepts `Bytes::Stream → [UInt32::U32; 8]`, and wraps with
-- `IxVMIO::address_to_stream(Blake3::digest_bytes(Blake3::hash(_)))` when `byteListAsStream = true`.
#guard compressionOpBody (.blake3 .hash) [("bs", WitnessIO.byteStreamTy)]
    WitnessIO.byteStreamTy [] none false == none
#guard compressionOpBody (.blake3 .hash) [("bs", WitnessIO.byteStreamTy)]
    blake3DigestTy [] none false == some (callE "Blake3::hash" [vE "bs"])
#guard compressionOpBody (.blake3 .hash) [("bs", WitnessIO.byteStreamTy)]
    WitnessIO.byteStreamTy [] none true ==
  some (callE "IxVMIO::address_to_stream"
    [callE "Blake3::digest_bytes" [callE "Blake3::hash" [vE "bs"]]])

-- 3. Transitive `isHintSafeTy` / `isHintSafeTyTransitive`: rejects enums directly,
-- transitively, or cyclically wrapping `DataByteListDesc`, while accepting flat enums.
private def testHintEnums : List Aiur.Generic.EnumDecl :=
  [ { name := "D5", constructors :=
        [{ name := "Nil", fields := [] }, { name := "Cons", fields := [.field, .ptr (.named "D5" [])] }] }
  , { name := "Wrap", constructors := [{ name := "mk", fields := [.named "D5" []] }] }
  , { name := "Outer", constructors := [{ name := "mk", fields := [.tuple [.field, .named "Wrap" []]] }] }
  , { name := "Loop", constructors := [{ name := "mk", fields := [.named "Loop" []] }] }
  , { name := "FlatDW", constructors := [{ name := "mk", fields := List.replicate 8 .field }] } ]

private def testHintDesc : WitnessIO.DataByteListDesc :=
  { enumName := "D5", nilCtor := "Nil", consCtor := "Cons" }

#guard isHintSafeTyTransitive testHintEnums testHintDesc (.named "Wrap" []) == false
#guard isHintSafeTyTransitive testHintEnums testHintDesc (.named "Outer" []) == false
#guard isHintSafeTy testHintDesc (.named "Outer" []) testHintEnums == false
#guard isHintSafeTyTransitive testHintEnums testHintDesc (.named "Loop" []) == false
#guard isHintSafeTyTransitive testHintEnums testHintDesc (.named "FlatDW" []) == true
#guard isHintSafeTy testHintDesc (.named "FlatDW" []) testHintEnums == true

/-- Compile-time Goldilocks smoke check verifying `StarkWire`-style nominal struct lowering:
`ExtGl` (`goldilocks.ext_{add,sub,mul,inv}`), `Digest32`/`Block16` (`blake3.compress` via
`Blake3::iv` + `Blake3::compress`), and `ByteList → Digest32` (`blake3.hash` via `Blake3::hash`),
elaborating cleanly through `Aiur.Modules.prepare` and passing `World.checkFunctions`,
`Blake3Spec.checkBlake3World`, and `WitnessIO.checkIxvmIOFunctions`. -/
def smokeCheckStarkWireIntrinsics (_ : Unit) : String :=
  let extTy : Lower.Ty := .named "ExtGl" []
  let u64bTy : Lower.Ty := .named "U64Bytes" []
  let digbTy : Lower.Ty := .named "DigestBytes" []
  let digTy : Lower.Ty := .named "Digest32" []
  let blkTy : Lower.Ty := .named "Block16" []
  let digFTy : Lower.Ty := .named "Digest32F" []
  let blkFTy : Lower.Ty := .named "Block16F" []
  let blTy : Lower.Ty := .named "ByteList" []
  let u32Ty : Lower.Ty := TypedRep.u32Ty
  let enums : List Aiur.Generic.EnumDecl :=
    [ { name := "ExtGl"
        constructors := [{ name := "mk", fields := [.field, .field, .field] }] }
    , { name := "U64Bytes"
        constructors := [{ name := "mk", fields := List.replicate 8 .field }] }
    , { name := "DigestBytes"
        constructors := [{ name := "mk", fields := List.replicate 4 u64bTy }] }
    , { name := "Digest32"
        constructors := [{ name := "mk", fields := List.replicate 8 u32Ty }] }
    , { name := "Block16"
        constructors := [{ name := "mk", fields := List.replicate 16 u32Ty }] }
    , { name := "Digest32F"
        constructors := [{ name := "mk", fields := List.replicate 8 .field }] }
    , { name := "Block16F"
        constructors := [{ name := "mk", fields := List.replicate 16 .field }] }
    , { name := "ByteList"
        constructors :=
          [ { name := "Nil", fields := [] }
          , { name := "Cons", fields := [.field, .ptr blTy] } ] } ]
  let dummyExt : Expr := .construct "ExtGl" (some []) "mk" [litE 0, litE 0, litE 0]
  let dummyU64b : Expr := .construct "U64Bytes" (some []) "mk" (List.replicate 8 (litE 0))
  let dummyDigb : Expr := .construct "DigestBytes" (some []) "mk" (List.replicate 4 dummyU64b)
  let dummyDig : Expr := .construct "Digest32" (some []) "mk"
    (List.replicate 8 (callE "UInt32::from_field" [litE 0]))
  let dummyBlk : Expr := .construct "Block16" (some []) "mk"
    (List.replicate 16 (callE "UInt32::from_field" [litE 0]))
  let dummyDigF : Expr := .construct "Digest32F" (some []) "mk" (List.replicate 8 (litE 0))
  let dummyBlkF : Expr := .construct "Block16F" (some []) "mk" (List.replicate 16 (litE 0))
  let fns : List Fn :=
    [ { name := "ext_add", params := [("a", extTy), ("b", extTy)], result := extTy,
        isInline := false, body := dummyExt }
    , { name := "ext_sub", params := [("a", extTy), ("b", extTy)], result := extTy,
        isInline := false, body := dummyExt }
    , { name := "ext_mul", params := [("a", extTy), ("b", extTy)], result := extTy,
        isInline := false, body := dummyExt }
    , { name := "ext_inv", params := [("a", extTy)], result := extTy,
        isInline := false, body := dummyExt }
    , { name := "to_u64_bytes", params := [("v", .field)], result := u64bTy,
        isInline := false, body := dummyU64b }
    , { name := "b3_compress"
        params := [("cv", digTy), ("m", blkTy), ("lo", u32Ty), ("hi", u32Ty),
                   ("len", u32Ty), ("fl", u32Ty)]
        result := digTy, isInline := false, body := dummyDig }
    , { name := "b3_hash", params := [("bs", blTy)], result := digTy,
        isInline := false, body := dummyDig }
    , { name := "b3_compress_f"
        params := [("cv", digFTy), ("m", blkFTy), ("lo", .field), ("hi", .field),
                   ("len", .field), ("fl", .field)]
        result := digFTy, isInline := false, body := dummyDigF }
    , { name := "b3_mmcs"
        params := [("a", digbTy), ("b", digbTy)]
        result := digbTy, isInline := false, body := dummyDigb }
    , { name := "b3_hash_f", params := [("bs", blTy)], result := digFTy,
        isInline := false, body := dummyDigF }
    , { name := "f0", params := [("x", .field)], result := .field, isInline := false
        body :=
          letE "bs" (.construct "ByteList" (some []) "Nil" []) <|
          letE "e0" (.construct "ExtGl" (some []) "mk" [vE "x", litE 1, litE 2]) <|
          letE "e1" (callE "ext_add" [vE "e0", vE "e0"]) <|
          letE "e2" (callE "ext_sub" [vE "e1", vE "e0"]) <|
          letE "e3" (callE "ext_mul" [vE "e2", vE "e1"]) <|
          letE "e4" (callE "ext_inv" [vE "e3"]) <|
          letE "ub" (callE "to_u64_bytes" [vE "x"]) <|
          letE "d0" (callE "b3_hash" [vE "bs"]) <|
          letE "u0" (callE "UInt32::from_field" [litE 0]) <|
          letE "d1" (callE "b3_compress" [vE "d0", dummyBlk, vE "u0", vE "u0", vE "u0", vE "u0"]) <|
          letE "df0" (callE "b3_hash_f" [vE "bs"]) <|
          letE "df1" (callE "b3_compress_f" [vE "df0", dummyBlkF, litE 0, litE 0, litE 0, litE 0]) <|
          letE "dm" (callE "b3_mmcs" [dummyDigb, dummyDigb]) <|
          Lower.matchE (vE "e4")
            [(.construct (.named "ExtGl" []) "mk" [.bind "c0", .wildcard, .wildcard],
              Lower.matchE (vE "ub")
                [(.construct (.named "U64Bytes" []) "mk"
                    [.bind "b0", .wildcard, .wildcard, .wildcard,
                     .wildcard, .wildcard, .wildcard, .wildcard],
                  Lower.matchE (vE "d1")
                    [(.construct (.named "Digest32" []) "mk"
                        [.bind "w0", .wildcard, .wildcard, .wildcard,
                         .wildcard, .wildcard, .wildcard, .wildcard],
                      Lower.matchE (vE "df1")
                        [(.construct (.named "Digest32F" []) "mk"
                            [.bind "wf0", .wildcard, .wildcard, .wildcard,
                             .wildcard, .wildcard, .wildcard, .wildcard],
                          Lower.matchE (vE "dm")
                            [(.construct (.named "DigestBytes" []) "mk"
                                [.construct (.named "U64Bytes" []) "mk"
                                    [.bind "mb0", .wildcard, .wildcard, .wildcard,
                                     .wildcard, .wildcard, .wildcard, .wildcard],
                                 .wildcard, .wildcard, .wildcard],
                              Lower.addE (Lower.addE (Lower.addE (Lower.addE (vE "c0") (vE "b0")) (vE "wf0")) (vE "mb0"))
                                (callE "Blake3::pack_word" [vE "w0"]))])])])])] } ]
  let lp0 : LoweredProgram :=
    { program := { functions := fns, enums := enums }
      tier := .u64
      exportReps := [.nat Lower.natLimit]
      demand := {}
      cert := default }
  let cfg : CompressionConfig :=
    { bindings :=
        [ { fnName := "ext_add", op := .goldilocks .extAdd, canInline := true }
        , { fnName := "ext_sub", op := .goldilocks .extSub, canInline := true }
        , { fnName := "ext_mul", op := .goldilocks .extMul, canInline := true }
        , { fnName := "ext_inv", op := .goldilocks .extInv, canInline := true }
        , { fnName := "to_u64_bytes", op := .goldilocks .toU64Bytes, canInline := false }
        , { fnName := "b3_compress", op := .blake3 .compress, canInline := true }
        , { fnName := "b3_hash", op := .blake3 .hash, canInline := false }
        , { fnName := "b3_compress_f", op := .blake3 .compress, canInline := true }
        , { fnName := "b3_mmcs", op := .blake3 .mmcsCompress, canInline := true }
        , { fnName := "b3_hash_f", op := .blake3 .hash, canInline := false } ]
      enums := enums
      enableGoldilocks := true
      enableBlake3 := true
      enableWitnessIO := false }
  let lp1 := lowerCompressionProgram cfg lp0
  -- Structured root (`f0`, no `main*`): `ByteList` enum must remain intact for entry attachment.
  if !lp1.program.enums.any (·.name == "ByteList") then "fail: ByteList_eliminated_without_main"
  else if !usesGoldilocksLibrary lp1.program.functions then "fail: goldilocks_not_lowered"
  else if !usesBlake3Library lp1.program.functions then "fail: blake3_not_lowered"
  else
    let modProg := linkedProgramWith Aiur.Library.U32.Goldilocks.F
      { linkBlake3 := true, witnessIO := false } lp1
    match Aiur.Modules.prepare modProg ["Prog::f0"] with
    | .error e => s!"prepare_error: {e}"
    | .ok prep =>
      let s := prep.environment.source
      if !World.checkFunctions s lp1.program then
        s!"fail: checkFunctions {reprStr (World.failing s lp1.program)}"
      else if !Blake3Spec.checkBlake3World s then "fail: checkBlake3World"
      else if !WitnessIO.checkIxvmIOFunctions s then "fail: checkIxvmIOFunctions"
      else "ok"

#guard smokeCheckStarkWireIntrinsics () == "ok"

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
  artifactBytesValid :
    ArtifactBytesValid compiled physical dcfg measures plan artifactKind artifactBytes
  artifactDigest : Ixon.Address
  digestEq : artifactDigest = Ixon.Address.blake3Pure artifactBytes

/-- `S8-05`: for any reusable `.program` `AliasedTypedCert`, `cert.artifactBytes` is literally
the output of `Aiur.Artifact.package` on the certificate's own checked plan, and
`cert.artifactDigest` is its exact pure-Lean BLAKE3 digest. -/
theorem AliasedTypedCert.artifactBytes_eq_package {P : Fir.Program} {shapeCert : Fir.Shape.ShapeCert}
    {sched : Schedule.CircuitSchedule} {lp : TypedLower.LoweredProgram}
    {moduleProg : Aiur.Modules.Program G} {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat}
    (cert : AliasedTypedCert (P := P) (shapeCert := shapeCert) (sched := sched) (lp := lp) prepared i)
    (hkind : cert.artifactKind = .program) :
    encodeCheckedPlan cert.compiled cert.physical cert.dcfg cert.measures cert.plan =
      .ok cert.artifactBytes ∧
    (∃ (ex : Aiur.Execution.Export G) (trace : ByteArray),
      Aiur.Artifact.package ex Aiur.Library.U32.Goldilocks.modulus ZMod.val (some trace) =
        .ok cert.artifactBytes) ∧
    cert.artifactDigest = Ixon.Address.blake3Pure cert.artifactBytes := by
  have hv := cert.artifactBytesValid
  rw [hkind] at hv
  dsimp only [ArtifactBytesValid] at hv
  obtain ⟨raw, _, _, bytecode, trace, _, _, _, _, _, hpkg⟩ := encodeCheckedPlan_eq_package hv
  exact ⟨hv, ⟨{ raw with bytecode }, trace, hpkg⟩, cert.digestEq⟩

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
