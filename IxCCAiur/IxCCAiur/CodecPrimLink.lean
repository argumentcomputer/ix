import IxCCAiur.CodecPrimSpec
import IxCCAiur.CompressionIntrinsics
import IxCCAiur.CompressionIntrinsicsProof
import IxCCAiur.InlineFuseProof
import IxCCAiur.CompiledCert
import IxCCAiur.TypedClaim

/-! # Certified Dynamic Codec-Primitive Linking for `IxCCAiur` (`IxCCAiur.CodecPrimLink`)

Provides certified `@[circuit_intrinsic "ixvm.codec.*"]` lowering, strictly monomorphic
`Bytes::Stream` / `DataByteList` adapter synthesis (NEVER `Rep.obj`!), demand-driven
multi-field linking, and end-to-end backward simulation soundness bridging `IxCCAiur`-compiled
programs to the verified, low-width `IxCodec` chips proved in `IxCCAiur.CodecPrimSpec` —
with zero TCB expansion, zero Ixon AST logic, and zero `IxCK` logic:

1. **Generic Codec Primitive Taxonomy (`CodecPrimOp`, 10 ops across 4 families)**:
   - Varint TagN readers (`"ixvm.codec.read_tag0"`, `"ixvm.codec.read_tag2"`,
     `"ixvm.codec.read_tag4"`) → `IxCodec::read_tag{0,2,4}`.
   - Fixed-width readers (`"ixvm.codec.read_u64_le"`, `"ixvm.codec.read_addr32"`) →
     `IxCodec::{read_u64_le,read_addr32}`.
   - Unrolled stream slice/skip (`"ixvm.codec.read_bytes_slice"`,
     `"ixvm.codec.skip_bytes_n"`) → `IxCodec::{read_bytes_slice,skip_bytes_n}`.
   - Stream serializers (`"ixvm.codec.write_tag0"`, `"ixvm.codec.write_tag4"`,
     `"ixvm.codec.write_u32_le"`) → `IxCodec::{write_tag0,write_tag4,write_u32_le}`.
2. **Strictly Monomorphic Adapter Synthesis (Zero `Rep.obj` / `Lower.objTy`)**:
   - Direct zero-copy `Bytes::Stream` canonical ABI (native 1-column `Field` scalars
     `lo56 < 2^56`, `hi8 < 256`, `[Field; 8]` words, `Bytes::Stream`), AND
   - Pre-elim `DataByteList` (`Prog::D<id>` with unboxed `Field` head and `&D<id>` tail),
     2-ctor `Bool` enum (`BoolEnumDesc`), 8-`Field` `DigestWords` struct, and monomorphic
     result structs (`ParseTagNDesc` supporting both `(lo56, hi8)` and `(lo32, hi32)` via
     `IxCodec::split_56_8_to_32_32`, `ParseAddrWordsDesc`, `ParseBytesDesc`, `SkipResDesc`).
   - Proves `EvalFn` soundness for both generated recursive `DataByteList` ↔ `Bytes::Stream`
     adapters (`eval_codecDataByteListToStream_sound`, `eval_codecStreamToDataByteList_sound`)
     directly over `WitnessIO.DataByteListRel` and `WitnessIO.ByteStreamRel`.
3. **Lowering Pass (`lowerCodecPrimOps`, `lowerCodecPrimProgram`), Resolver & Validator**:
   - `resolveCodecPrimBindings` & fail-closed `validateCodecPrimBindings` from
     `Schedule.CircuitSchedule`,
   - Complete `Lower.isPlainExpr = true` preservation proofs (`codecPrimOpExpr_plain`,
     `codecPrimOpBody_plain`, `lowerCodecPrimExpr_plain`, `lowerCodecPrimFn_plain`,
     `lowerCodecPrimOps_plain`).
4. **Deduplicated Demand-Driven Linker & World Check**:
   - `usesCodecPrimLibrary`, `linkedProgramWithCodecPrimNat`, `linkedProgramWithCodecPrim`,
     `checkCodecPrimLinkedWorld`, `checkCodecPrimLinkedWorld_sound`.
5. **Certified Per-Op & Whole-Program Backward Soundness**:
   - `CodecPrimOpSpec` & `evalFn_codecPrimOp_sound` discharging all 10 ops directly from
     `CodecPrimSpec.CodecPrimContracts`,
   - Whole-program backward simulation (`lowerCodecPrimOpsCore_backward`,
     `lowerCodecPrimOps_backward`, `CodecPrimLowerBridge`, concrete 3-field corollaries for
     Goldilocks / BN254 `Fr` / BLS12-381 `Fr`), and end-to-end `Claim.Accepted` /
     `CodecPrimCert` composition.
6. **Goldilocks Dual-Mode Elaboration Smoke Check & Kernel-Checked Axiom Fences**:
   - `#guard smokeCheckCodecPrimLink () == "ok"` verifying BOTH `Bytes::Stream` zero-copy AND
     `DataByteList` pre-elim lowering + `Aiur.Modules.prepare`,
   - `#guard_msgs in #print axioms` strictly `[propext, Classical.choice, Quot.sound]`.

Strictly pure Lean 4, total (zero `partial`), zero `sorry`, zero `admit`, zero `axiom`,
zero `native_decide`, zero `bv_decide`. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.CodecPrimLink

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.AiurBackend.Lower
  (Expr Pat Fn natLimit moduleName qualified qualifyName qualifyPat qualifyExpr
   qualifyPatF qualifyExprF hasDoubleColon allDistinct allDistinct_iff_nodup
   isPlainExpr isPlainList isPlainArms isPlainExpr_qualifyExprF
   vE litE letE matchE callE funName entryName)
open IxCC.AiurBackend.Gadgets
  (FieldCompatible goldilocks_fieldCompatible WorldHasFn
   evalFn_plain_inv evalExpr_literal_inv evalExpr_var_inv evalExpr_call_inv
   evalExpr_call1_inv evalExpr_call2_inv evalExpr_tuple2_inv evalExpr_let_bind_inv)
open IxCC.AiurBackend.TypedGadgets (FieldCompatible64 fieldCompatible64_goldilocks)
open IxCC.AiurBackend.TypedRep (Rep)
open IxCC.AiurBackend.TypedLower (LoweredProgram)
open IxCC.AiurBackend.InlineFuse (pruneUnreachable)
open IxCC.AiurBackend.InlineFuseProof
  (SameAuxWorld WorldHasFns WorldProvidesFns WorldSub
   evalFn_of_worldSub pruneUnreachable_backward world_transformBodies_backward
   map_qualifyExprF map_qualifyArmsF)
open IxCC.AiurBackend.Backward
  (EvalExprN EvalArgsN EvalFnN evalFnN_plain_inv
   evalExprN_literal_inv evalExprN_var_inv evalExprN_let_bind_inv
   evalExprN_call_inv evalExprN_store_inv evalExprN_load_inv)
open IxCC.AiurBackend.Blake3Spec
  (byteStreamEnum byteStreamEnum_ctor bv bv_ofNat byte_lt toNat_ofNat_lt
   evalExpr_var_eq selectArm_nil_inv selectArm_cons_inv)
open IxCC.AiurBackend.WitnessIO
  (u8Ty byteStreamTy ByteStreamRel DataByteListRel)
open IxCC.AiurBackend.CompressionIntrinsics
  (AliasSpec checkAliasEntry LinkConfig
   usesGoldilocksLibrary usesBlake3Library usesStarkIOLibrary usesKzgIOLibrary
   usesIxvmIOLibrary checkCompressionWorld aliasEntry_sound_of_check)
open IxCC.AiurBackend.CompressionIntrinsicsProof
  (GLF depth_characteristic_goldilocks depth_characteristic_bn254 depth_characteristic_bls12381
   natLimit_le_goldilocks natLimit_le_bn254 natLimit_le_bls12381
   val_natCast_lt_zmod vals_of_fields_zmod checkCompressionWorld_sound)
open IxCC.AiurBackend.FieldLowerProof
  (fieldCompatible64_bn254 fieldCompatible64_bls12381)
open IxCC.AiurBackend.CodecPrimSpec
  (u64Limit split56 decodeTagN0 decodeTagN2 decodeTagN4 decodeU64LE decodeAddr32
   takeBytesSlice skipBytesN encodeU32LE encodeTagN0 encodeTagN4
   codecPrimModule checkCodecPrimWorld checkCodecPrimBaseFns checkCodecPrimFunctions
   CodecPrimBaseContracts CodecPrimContracts qualifyName_ixCodec)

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

section AdapterSoundness

variable {F : Type} [Field F] [DecidableEq F]

private theorem hasDoubleColon_append_of_false {pfx s : String}
    (hp : hasDoubleColon pfx.toList = false) (hs : hasDoubleColon s.toList = false)
    (hlast : pfx.toList.getLast? ≠ some ':') :
    hasDoubleColon (pfx ++ s).toList = false := by
  rw [String.toList_append]
  have aux : ∀ (a b : List Char),
      hasDoubleColon a = false → hasDoubleColon b = false →
      a.getLast? ≠ some ':' → hasDoubleColon (a ++ b) = false := by
    intro a
    induction a with
    | nil => intro b _ hb _; exact hb
    | cons c1 rest ih =>
      intro b ha hb hlast'
      cases rest with
      | nil =>
        cases b with
        | nil => rw [List.append_nil]; exact ha
        | cons d1 btail =>
          simp only [List.getLast?_singleton, ne_eq, Option.some.injEq] at hlast'
          simp only [List.cons_append, List.nil_append, hasDoubleColon, Bool.or_eq_false_iff,
            Bool.and_eq_false_iff, beq_eq_false_iff_ne]
          exact ⟨Or.inl hlast', hb⟩
      | cons c2 rtail =>
        simp only [hasDoubleColon, Bool.or_eq_false_iff] at ha
        simp only [List.cons_append, hasDoubleColon, Bool.or_eq_false_iff]
        exact ⟨ha.1, ih b ha.2 hb (by rw [List.getLast?_cons_cons] at hlast'; exact hlast')⟩
  exact aux pfx.toList s.toList hp hs hlast

private theorem hasDoubleColon_append_of_head_ne {a b : String}
    (ha : hasDoubleColon a.toList = false) (hb : hasDoubleColon b.toList = false)
    (hhead : b.toList.head? ≠ some ':') :
    hasDoubleColon (a ++ b).toList = false := by
  rw [String.toList_append]
  have aux : ∀ (xs ys : List Char),
      hasDoubleColon xs = false → hasDoubleColon ys = false →
      ys.head? ≠ some ':' → hasDoubleColon (xs ++ ys) = false := by
    intro xs
    induction xs with
    | nil => intro ys _ hb _; exact hb
    | cons c1 rest ih =>
      intro ys ha hb hh
      cases rest with
      | nil =>
        cases ys with
        | nil => rw [List.append_nil]; exact ha
        | cons d1 ytail =>
          simp only [List.head?_cons, ne_eq, Option.some.injEq] at hh
          simp only [List.cons_append, List.nil_append, hasDoubleColon, Bool.or_eq_false_iff,
            Bool.and_eq_false_iff, beq_eq_false_iff_ne]
          exact ⟨Or.inr hh, hb⟩
      | cons c2 rtail =>
        simp only [hasDoubleColon, Bool.or_eq_false_iff] at ha
        simp only [List.cons_append, hasDoubleColon, Bool.or_eq_false_iff]
        exact ⟨ha.1, ih ys ha.2 hb hh⟩
  exact aux a.toList b.toList ha hb hhead

private theorem qualifyName_codecDataByteListToStream (d : MonoByteListDesc)
    (hno : hasDoubleColon d.enumName.toList = false) :
    qualifyName (codecDataByteListToStreamName d) = qualified (codecDataByteListToStreamName d) := by
  have h1 : hasDoubleColon ("_codec_" ++ d.enumName).toList = false :=
    hasDoubleColon_append_of_false (by decide) hno (by decide)
  have h2 : hasDoubleColon (codecDataByteListToStreamName d).toList = false := by
    unfold codecDataByteListToStreamName
    exact hasDoubleColon_append_of_head_ne h1 (by decide) (by decide)
  simp [qualifyName, h2]

private theorem qualifyName_codecStreamToDataByteList (d : MonoByteListDesc)
    (hno : hasDoubleColon d.enumName.toList = false) :
    qualifyName (codecStreamToDataByteListName d) = qualified (codecStreamToDataByteListName d) := by
  have h1 : hasDoubleColon (codecStreamToDataByteListName d).toList = false :=
    hasDoubleColon_append_of_false (by decide) hno (by decide)
  simp [qualifyName, h1]

private theorem qualifyName_eq_of_no_colon {s : String} (hno : hasDoubleColon s.toList = false) :
    qualifyName s = qualified s := by
  simp [qualifyName, hno]

private theorem evalExprN_var_eq {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {nm : String} {v r : SourceValue F} {h h' : Heap F}
    (hl : locals.find? (·.1 == nm) = some (nm, v))
    (ev : EvalExprN world d types locals (.var nm) h r h') :
    r = v ∧ h' = h := by
  obtain ⟨hfind, rfl⟩ := evalExprN_var_inv ev
  rw [hl, Option.some.injEq, Prod.mk.injEq] at hfind
  exact ⟨hfind.2.symm, rfl⟩

private theorem evalExprN_match_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {e : Aiur.Generic.Expr F}
    {arms : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals (.matchValue e arms) h r h') :
    ∃ v hm bs body,
      EvalExprN world d types locals e h v hm ∧
      SourceSemantics.selectArm world types hm v arms = .ok (some (bs, body)) ∧
      EvalExprN world d types (bs ++ locals) body hm r h' := by
  cases ev with
  | matchValue hv hs hb => exact ⟨_, _, _, _, hv, hs, hb⟩

private theorem evalExprN_call1_inv {world : World F} {d : Nat} {locals : Environment F Nat}
    {f : String} {e0 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d [] locals (.call f (some []) [e0]) h r h') :
    ∃ d' v0 hm, d' < d ∧
      EvalExprN world d [] locals e0 h v0 hm ∧
      EvalFnN world d' f [v0] hm r h' := by
  obtain ⟨d', vs, hm, hlt, hargs, hfn⟩ := evalExprN_call_inv ev
  cases hargs with | cons a0 t1 =>
  cases t1
  exact ⟨d', _, _, hlt, a0, hfn⟩

private theorem eval_codecDataByteListToStream_N {world : World F}
    (fc : FieldCompatible F) (base : CodecPrimBaseContracts world) (d : MonoByteListDesc)
    (hno : hasDoubleColon d.enumName.toList = false)
    (hfn : WorldHasFn world (qualified (codecDataByteListToStreamName d)) ["xs"]
      (qualifyExprF F (codecDataByteListToStreamBody d .field))) :
    ∀ (depth : Nat) {bs : List UInt8} {v r : SourceValue F} {h h' : Heap F},
      DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor h bs v →
      EvalFnN world depth (qualified (codecDataByteListToStreamName d)) [v] h r h' →
      Heap.Extends h h' ∧ ByteStreamRel h' bs r := by
  intro depth
  induction depth using Nat.strongRecOn with
  | ind depth ih =>
    intro bs v r h h' hbs evN
    have hplain : isPlainExpr (qualifyExprF F (codecDataByteListToStreamBody d .field)) = true := by
      rw [isPlainExpr_qualifyExprF]; exact isPlainExpr_codecDataByteListToStreamBody d .field
    obtain ⟨_, body⟩ := evalFnN_plain_inv hfn hplain evN
    have hqD : qualifyName d.enumName = qualified d.enumName := qualifyName_eq_of_no_colon hno
    have hqSelf := qualifyName_codecDataByteListToStream d hno
    have hqList : qualifyName "Lists::Node" = "Lists::Node" := by
      simp [qualifyName, hasDoubleColon]
    have hqFF : qualifyName "UInt8::from_field" = "UInt8::from_field" := by
      simp [qualifyName, hasDoubleColon]
    simp only [codecDataByteListToStreamBody, matchE, callE, vE, qualifyExprF, qualifyExpr,
      qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map, Option.map_some,
      Lower.qualifyTy, hqD, hqSelf, hqList, hqFF] at body
    obtain ⟨vx, _, _, _, evX, hsel, evArm⟩ := evalExprN_match_inv body
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evX
    have hctor : constructorName [] (.named (qualified d.enumName) []) = qualified d.enumName := by
      simp [constructorName, Generic.Ty.toCore, Instance.symbol]
    have hinst : instanceName [] "Lists::Node" (some [.field]) = byteStreamEnum :=
      Blake3Spec.byteStreamEnum_inst
    cases hbs with
    | nil =>
      rcases selectArm_cons_inv hsel with ⟨hm, rfl⟩ | ⟨hnoM, _⟩
      · simp [World.matchPattern, matchPatternWith, hctor, matchListWith,
          bind, Except.bind, pure, Except.pure] at hm
        subst hm
        obtain ⟨vNode, hm', evC, rfl, rfl⟩ := evalExprN_store_inv (by simpa using evArm)
        cases evC with
        | construct ha =>
          cases ha
          rw [hinst]
          exact ⟨Heap.Extends.snoc _ _, by simpa using ByteStreamRel.allocNil _⟩
      · simp [World.matchPattern, matchPatternWith, hctor, matchListWith,
          bind, Except.bind, pure, Except.pure] at hnoM
    | @cons b tl addr tailVal hcell htl =>
      rcases selectArm_cons_inv hsel with ⟨hm, _⟩ | ⟨_, hsel2⟩
      · simp [World.matchPattern, matchPatternWith, hctor, pure, Except.pure] at hm
      · rcases selectArm_cons_inv hsel2 with ⟨hm2, rfl⟩ | ⟨hno2, _⟩
        · simp [World.matchPattern, matchPatternWith, hctor, matchListWith,
            bind, Except.bind, pure, Except.pure] at hm2
          subst hm2
          obtain ⟨vNode, hm', evC, rfl, rfl⟩ := evalExprN_store_inv (by simpa using evArm)
          cases evC with
          | construct ha =>
            cases ha with | cons eHd t1 =>
            cases t1 with | cons eTl t2 =>
            cases t2
            obtain ⟨_, vb', _, _, evB, calFF⟩ := evalExprN_call1_inv eHd
            obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evB
            obtain ⟨rfl, rfl, bNat, hbLt, hbEq⟩ := base.u8_from_field _ _ _ _ calFF.toEvalFn
            have hbId : bNat = b.toNat :=
              fc.natCast_inj (by omega) (by have := b.toNat_lt; omega) (Value.field.inj hbEq).symm
            subst hbId
            obtain ⟨d', vRest, _, hltD, evLoad, calRec⟩ := evalExprN_call1_inv eTl
            obtain ⟨vPtr, evR, hload⟩ := evalExprN_load_inv evLoad
            obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evR
            have hty : tailVal.type = .enum (qualified d.enumName) := by cases htl <;> simp
            simp [loadValue, hcell, hty, bind, Except.bind, pure, Except.pure] at hload
            subst hload
            obtain ⟨extTl, hStreamTl⟩ := ih d' hltD htl calRec
            rw [hinst]
            refine ⟨extTl.trans (Heap.Extends.snoc _ _), ?_⟩
            simpa [bv] using ByteStreamRel.allocCons (b := b) hStreamTl
        · simp [World.matchPattern, matchPatternWith, hctor, matchListWith,
            bind, Except.bind, pure, Except.pure] at hno2

/-- **Certified soundness of `Prog::_codec_<D>_to_stream`**: faithfully converts any
monomorphic `DataByteListRel` representing `bs : List UInt8` into a checked `Bytes::Stream`
for the exact same `bs`, extending the heap monotonically. -/
theorem eval_codecDataByteListToStream_sound {world : World F}
    (fc : FieldCompatible F) (base : CodecPrimBaseContracts world) (d : MonoByteListDesc)
    (hno : hasDoubleColon d.enumName.toList = false)
    (hfn : WorldHasFn world (qualified (codecDataByteListToStreamName d)) ["xs"]
      (qualifyExprF F (codecDataByteListToStreamBody d .field)))
    {bs : List UInt8} {v r : SourceValue F} {h h' : Heap F}
    (hbs : DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor h bs v)
    (ev : EvalFn world (qualified (codecDataByteListToStreamName d)) [v] h r h') :
    Heap.Extends h h' ∧ ByteStreamRel h' bs r := by
  obtain ⟨depth, evN⟩ := EvalFnN.ofEvalFn ev
  exact eval_codecDataByteListToStream_N fc base d hno hfn depth hbs evN

private theorem eval_codecStreamToDataByteList_N {world : World F}
    (base : CodecPrimBaseContracts world) (d : MonoByteListDesc)
    (hno : hasDoubleColon d.enumName.toList = false)
    (hfn : WorldHasFn world (qualified (codecStreamToDataByteListName d)) ["s"]
      (qualifyExprF F (codecStreamToDataByteListBody d .field))) :
    ∀ (depth : Nat) {bs : List UInt8} {sPtr r : SourceValue F} {h h' : Heap F},
      ByteStreamRel h bs sPtr →
      EvalFnN world depth (qualified (codecStreamToDataByteListName d)) [sPtr] h r h' →
      Heap.Extends h h' ∧ DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor h' bs r := by
  intro depth
  induction depth using Nat.strongRecOn with
  | ind depth ih =>
    intro bs sPtr r h h' hbs evN
    have hplain : isPlainExpr (qualifyExprF F (codecStreamToDataByteListBody d .field)) = true := by
      rw [isPlainExpr_qualifyExprF]; exact isPlainExpr_codecStreamToDataByteListBody d .field
    obtain ⟨_, body⟩ := evalFnN_plain_inv hfn hplain evN
    have hqD : qualifyName d.enumName = qualified d.enumName := qualifyName_eq_of_no_colon hno
    have hqSelf := qualifyName_codecStreamToDataByteList d hno
    have hqList : qualifyName "Lists::Node" = "Lists::Node" := by
      simp [qualifyName, hasDoubleColon]
    have hqTF : qualifyName "UInt8::to_field" = "UInt8::to_field" := by
      simp [qualifyName, hasDoubleColon]
    simp only [codecStreamToDataByteListBody, matchE, callE, vE, qualifyExprF, qualifyExpr,
      qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map, Option.map_some,
      Lower.qualifyTy, hqD, hqSelf, hqList, hqTF] at body
    obtain ⟨vNode, hm0, _, _, evLoad, hsel, evArm⟩ := evalExprN_match_inv body
    obtain ⟨ptr', evS, hload⟩ := evalExprN_load_inv evLoad
    obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evS
    have hinstD : instanceName [] (qualified d.enumName) (some []) = qualified d.enumName := by
      simp [instanceName, Instance.symbol]
    cases hbs with
    | @nil addr hcell =>
      obtain rfl := Except.ok.inj ((Blake3Spec.load_cell hcell).symm.trans hload)
      rcases selectArm_cons_inv hsel with ⟨hm, rfl⟩ | ⟨hnoM, _⟩
      · simp [World.matchPattern, matchPatternWith, byteStreamEnum_ctor, matchListWith,
          bind, Except.bind, pure, Except.pure] at hm
        subst hm
        have evC : EvalExprN world depth [] [("s", .ptr (.enum byteStreamEnum) addr)]
            (.construct (qualified d.enumName) (some []) d.nilCtor []) hm0 r h' := by
          simpa using evArm
        cases evC with
        | construct ha =>
          cases ha; rw [hinstD]
          exact ⟨Heap.Extends.refl _, .nil⟩
      · simp [World.matchPattern, matchPatternWith, byteStreamEnum_ctor, matchListWith,
          bind, Except.bind, pure, Except.pure] at hnoM
    | @cons b tl addr vhd tailPtr hcell hhd htl =>
      have hhdEq : vhd = .field (b.toNat : F) := hhd
      subst hhdEq
      obtain rfl := Except.ok.inj ((Blake3Spec.load_cell hcell).symm.trans hload)
      rcases selectArm_cons_inv hsel with ⟨hm, _⟩ | ⟨_, hsel2⟩
      · simp [World.matchPattern, matchPatternWith, byteStreamEnum_ctor, pure, Except.pure] at hm
      · rcases selectArm_cons_inv hsel2 with ⟨hm2, rfl⟩ | ⟨hno2, _⟩
        · simp [World.matchPattern, matchPatternWith, byteStreamEnum_ctor, matchListWith,
            bind, Except.bind, pure, Except.pure] at hm2
          subst hm2
          have evC : EvalExprN world depth []
              ([("b", .field (b.toNat : F)), ("rest", tailPtr)] ++
                [("s", .ptr (.enum byteStreamEnum) addr)])
              (.construct (qualified d.enumName) (some []) d.consCtor
                [.call "UInt8::to_field" (some []) [.var "b"],
                 .store (.call (qualified (codecStreamToDataByteListName d)) (some []) [.var "rest"])])
              hm0 r h' := by simpa using evArm
          cases evC with
          | construct ha =>
            cases ha with | cons eHd t1 =>
            cases t1 with | cons eTl t2 =>
            cases t2
            obtain ⟨_, vb', _, _, evB, calTF⟩ := evalExprN_call1_inv eHd
            obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evB
            obtain ⟨rfl, rfl⟩ := base.u8_to_field _ _ _ _ calTF.toEvalFn
            obtain ⟨vTail, hm', evRec, rfl, rfl⟩ := evalExprN_store_inv eTl
            obtain ⟨d', vRest, _, hltD, evR, calRec⟩ := evalExprN_call1_inv evRec
            obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evR
            obtain ⟨extTl, hDataTl⟩ := ih d' hltD htl calRec
            have hty : vTail.type = .enum (qualified d.enumName) := by
              cases hDataTl <;> simp
            rw [hinstD, hty]
            exact ⟨extTl.trans (Heap.Extends.snoc hm' _),
              .cons (by simp) (hDataTl.mono (Heap.Extends.snoc hm' _))⟩
        · simp [World.matchPattern, matchPatternWith, byteStreamEnum_ctor, matchListWith,
            bind, Except.bind, pure, Except.pure] at hno2

/-- **Certified soundness of `Prog::_codec_stream_to_<D>`**: faithfully converts any
`Bytes::Stream` representing `bs : List UInt8` into a monomorphic `DataByteListRel`
for the exact same `bs`, extending the heap monotonically. -/
theorem eval_codecStreamToDataByteList_sound {world : World F}
    (base : CodecPrimBaseContracts world) (d : MonoByteListDesc)
    (hno : hasDoubleColon d.enumName.toList = false)
    (hfn : WorldHasFn world (qualified (codecStreamToDataByteListName d)) ["s"]
      (qualifyExprF F (codecStreamToDataByteListBody d .field)))
    {bs : List UInt8} {sPtr r : SourceValue F} {h h' : Heap F}
    (hbs : ByteStreamRel h bs sPtr)
    (ev : EvalFn world (qualified (codecStreamToDataByteListName d)) [sPtr] h r h') :
    Heap.Extends h h' ∧ DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor h' bs r := by
  obtain ⟨depth, evN⟩ := EvalFnN.ofEvalFn ev
  exact eval_codecStreamToDataByteList_N base d hno hfn depth hbs evN

end AdapterSoundness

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

/-! ### Plainness Preservation Proofs (`Lower.isPlainExpr = true`, Zero `sorry`) -/

private theorem isPlainList_paramVars (ps : List (String × Lower.Ty)) :
    isPlainList (ps.map fun p => vE p.1) = true := by
  induction ps with
  | nil => rfl
  | cons _ rest ih => simp only [List.map, isPlainList, Bool.and_eq_true]; exact ⟨rfl, ih⟩

private theorem unwrapStreamE_plain (k : StreamRepKind) (nm : String) (useIxvm : Bool := false) :
    isPlainExpr (unwrapStreamE k nm useIxvm) = true := by
  cases k <;> cases useIxvm <;> rfl

private theorem wrapStreamE_plain (k : StreamRepKind) {e : Expr} (he : isPlainExpr e = true)
    (useIxvm : Bool := false) :
    isPlainExpr (wrapStreamE k e useIxvm) = true := by
  cases k with
  | byteStream => exact he
  | dataByteList d => cases useIxvm <;> simp [wrapStreamE, callE, isPlainExpr, isPlainList, he]

private theorem wrapStreamE_plain_var (k : StreamRepKind) (nm : String) (useIxvm : Bool := false) :
    isPlainExpr (wrapStreamE k (.var nm) useIxvm) = true :=
  wrapStreamE_plain k rfl useIxvm

private theorem wrapBoolE_plain (k : BoolRepKind) {e : Expr} (he : isPlainExpr e = true) :
    isPlainExpr (wrapBoolE k e) = true := by
  cases k with
  | field => exact he
  | boolEnum bd => simp [wrapBoolE, matchE, isPlainExpr, isPlainArms, isPlainList, he]

private theorem wrapBoolE_plain_var (k : BoolRepKind) (nm : String) :
    isPlainExpr (wrapBoolE k (.var nm)) = true :=
  wrapBoolE_plain k rfl

private theorem wrapWords8E_plain (k : Words8RepKind) (nm : String) :
    isPlainExpr (wrapWords8E k nm) = true := by
  cases k <;> rfl

theorem codecPrimOpExpr_plain {op : CodecPrimOp} {xs : List Expr} {e : Expr}
    (h : codecPrimOpExpr op xs = some e) (hxs : isPlainList xs = true) :
    isPlainExpr e = true := by
  unfold codecPrimOpExpr at h
  split at h
  · injection h with h; subst h; simp [callE, isPlainExpr, hxs]
  · cases h

theorem codecPrimAdaptedBody_plain {enums : List Aiur.Generic.EnumDecl} {splitTagToU32 : Bool}
    {useIxvmStreamAdapters : Bool}
    {op : CodecPrimOp} {params : List (String × Lower.Ty)} {resultTy : Lower.Ty} {e : Expr}
    (h : codecPrimAdaptedBody enums splitTagToU32 op params resultTy useIxvmStreamAdapters = some e) :
    isPlainExpr e = true := by
  cases op <;> simp only [codecPrimAdaptedBody] at h
  · -- readTag0
    rcases params with _ | ⟨⟨ps, ts⟩, _ | _⟩ <;> simp only [bind, Option.bind] at h
    · cases h
    · cases hsk : findStreamRepKind enums ts with
      | none => simp [hsk] at h
      | some sk =>
        simp only [hsk] at h
        split at h
        · injection h with h; subst h; simp [callE, isPlainExpr, isPlainList, unwrapStreamE_plain]
        · cases htd : findParseTagNDesc enums resultTy with
          | none => simp [htd] at h
          | some td =>
            simp only [htd, Option.some.injEq] at h; subst h
            cases splitTagToU32 <;> cases td.hasFlag <;>
              simp [callE, letE, litE, vE, isPlainExpr, isPlainList, unwrapStreamE_plain,
                wrapBoolE_plain_var, wrapStreamE_plain_var]
    · cases h
  · -- readTag2
    rcases params with _ | ⟨⟨ps, ts⟩, _ | _⟩ <;> simp only [bind, Option.bind] at h
    · cases h
    · cases hsk : findStreamRepKind enums ts with
      | none => simp [hsk] at h
      | some sk =>
        simp only [hsk] at h
        split at h
        · injection h with h; subst h; simp [callE, isPlainExpr, isPlainList, unwrapStreamE_plain]
        · cases htd : findParseTagNDesc enums resultTy with
          | none => simp [htd] at h
          | some td =>
            simp only [htd] at h
            split at h
            · cases h
            · simp only [Option.some.injEq] at h; subst h
              cases splitTagToU32 <;>
                simp [callE, letE, vE, isPlainExpr, isPlainList, unwrapStreamE_plain,
                  wrapBoolE_plain_var, wrapStreamE_plain_var]
    · cases h
  · -- readTag4
    rcases params with _ | ⟨⟨ps, ts⟩, _ | _⟩ <;> simp only [bind, Option.bind] at h
    · cases h
    · cases hsk : findStreamRepKind enums ts with
      | none => simp [hsk] at h
      | some sk =>
        simp only [hsk] at h
        split at h
        · injection h with h; subst h; simp [callE, isPlainExpr, isPlainList, unwrapStreamE_plain]
        · cases htd : findParseTagNDesc enums resultTy with
          | none => simp [htd] at h
          | some td =>
            simp only [htd] at h
            split at h
            · cases h
            · simp only [Option.some.injEq] at h; subst h
              cases splitTagToU32 <;>
                simp [callE, letE, vE, isPlainExpr, isPlainList, unwrapStreamE_plain,
                  wrapBoolE_plain_var, wrapStreamE_plain_var]
    · cases h
  · -- readU64Le
    rcases params with _ | ⟨⟨pn, tn⟩, _ | ⟨⟨ps, ts⟩, _ | _⟩⟩ <;> simp only [bind, Option.bind] at h
    · cases h
    · cases h
    · split at h
      · cases h
      · cases hsk : findStreamRepKind enums ts with
        | none => simp [hsk] at h
        | some sk =>
          simp only [hsk] at h
          split at h
          · injection h with h; subst h; simp [callE, vE, isPlainExpr, isPlainList, unwrapStreamE_plain]
          · cases htd : findParseTagNDesc enums resultTy with
            | none => simp [htd] at h
            | some td =>
              simp only [htd, Option.some.injEq] at h; subst h
              cases splitTagToU32 <;> cases td.hasFlag <;>
                simp [callE, letE, litE, vE, isPlainExpr, isPlainList, unwrapStreamE_plain,
                  wrapBoolE_plain_var, wrapStreamE_plain_var]
    · cases h
  · -- readAddr32
    rcases params with _ | ⟨⟨ps, ts⟩, _ | _⟩ <;> simp only [bind, Option.bind] at h
    · cases h
    · cases hsk : findStreamRepKind enums ts with
      | none => simp [hsk] at h
      | some sk =>
        simp only [hsk] at h
        split at h
        · injection h with h; subst h; simp [callE, isPlainExpr, isPlainList, unwrapStreamE_plain]
        · cases had : findParseAddrWordsDesc enums resultTy with
          | none => simp [had] at h
          | some ad =>
            simp only [had, Option.some.injEq] at h; subst h
            simp [callE, letE, vE, isPlainExpr, isPlainList, unwrapStreamE_plain,
              wrapBoolE_plain_var, wrapWords8E_plain, wrapStreamE_plain_var]
    · cases h
  · -- readBytesSlice
    rcases params with _ | ⟨⟨pn, tn⟩, _ | ⟨⟨ps, ts⟩, _ | _⟩⟩ <;> simp only [bind, Option.bind] at h
    · cases h
    · cases h
    · split at h
      · cases h
      · cases hsk : findStreamRepKind enums ts with
        | none => simp [hsk] at h
        | some sk =>
          simp only [hsk] at h
          split at h
          · injection h with h; subst h; simp [callE, vE, isPlainExpr, isPlainList, unwrapStreamE_plain]
          · cases hbd : findParseBytesDesc enums resultTy with
            | none => simp [hbd] at h
            | some bd =>
              simp only [hbd, Option.some.injEq] at h; subst h
              simp [callE, letE, vE, isPlainExpr, isPlainList, unwrapStreamE_plain,
                wrapBoolE_plain_var, wrapStreamE_plain_var]
    · cases h
  · -- skipBytesN
    rcases params with _ | ⟨⟨pn, tn⟩, _ | ⟨⟨ps, ts⟩, _ | _⟩⟩ <;> simp only [bind, Option.bind] at h
    · cases h
    · cases h
    · split at h
      · cases h
      · cases hsk : findStreamRepKind enums ts with
        | none => simp [hsk] at h
        | some sk =>
          simp only [hsk] at h
          split at h
          · injection h with h; subst h; simp [callE, vE, isPlainExpr, isPlainList, unwrapStreamE_plain]
          · cases hsd : findSkipResDesc enums resultTy with
            | none => simp [hsd] at h
            | some sd =>
              simp only [hsd, Option.some.injEq] at h; subst h
              simp [callE, letE, vE, isPlainExpr, isPlainList, unwrapStreamE_plain,
                wrapBoolE_plain_var, wrapStreamE_plain_var]
    · cases h
  · -- writeU32Le
    rcases params with _ | ⟨⟨pw, tw⟩, _ | ⟨⟨pt, tt⟩, _ | _⟩⟩ <;> simp only [bind, Option.bind] at h
    · cases h
    · cases h
    · split at h
      · cases h
      · cases hi : findStreamRepKind enums tt with
        | none => simp [hi] at h
        | some skIn =>
          cases ho : findStreamRepKind enums resultTy with
          | none => simp [hi, ho] at h
          | some skOut =>
            simp only [hi, ho, Option.some.injEq] at h; subst h
            exact wrapStreamE_plain skOut (by simp [callE, vE, isPlainExpr, isPlainList, unwrapStreamE_plain]) useIxvmStreamAdapters
    · cases h
  · -- writeTag0
    rcases params with _ | ⟨⟨pw, tw⟩, _ | ⟨⟨pt, tt⟩, _ | _⟩⟩ <;> simp only [bind, Option.bind] at h
    · cases h
    · cases h
    · split at h
      · cases h
      · cases hi : findStreamRepKind enums tt with
        | none => simp [hi] at h
        | some skIn =>
          cases ho : findStreamRepKind enums resultTy with
          | none => simp [hi, ho] at h
          | some skOut =>
            simp only [hi, ho, Option.some.injEq] at h; subst h
            exact wrapStreamE_plain skOut (by simp [callE, vE, isPlainExpr, isPlainList, unwrapStreamE_plain]) useIxvmStreamAdapters
    · cases h
  · -- writeTag4
    rcases params with _ | ⟨⟨pf, tf⟩, _ | ⟨⟨pv, tv⟩, _ | ⟨⟨pt, tt⟩, _ | _⟩⟩⟩ <;> simp only [bind, Option.bind] at h
    · cases h
    · cases h
    · cases h
    · split at h
      · cases h
      · cases hi : findStreamRepKind enums tt with
        | none => simp [hi] at h
        | some skIn =>
          cases ho : findStreamRepKind enums resultTy with
          | none => simp [hi, ho] at h
          | some skOut =>
            simp only [hi, ho, Option.some.injEq] at h; subst h
            exact wrapStreamE_plain skOut (by simp [callE, vE, isPlainExpr, isPlainList, unwrapStreamE_plain]) useIxvmStreamAdapters
    · cases h

theorem codecPrimOpBody_plain {op : CodecPrimOp} {params : List (String × Lower.Ty)}
    {resultTy : Lower.Ty} {enums : List Aiur.Generic.EnumDecl} {splitTagToU32 : Bool}
    {useIxvmStreamAdapters : Bool} {e : Expr}
    (h : codecPrimOpBody op params resultTy enums splitTagToU32 useIxvmStreamAdapters = some e) :
    isPlainExpr e = true := by
  unfold codecPrimOpBody at h
  split at h
  · injection h with h; subst h; simp [callE, isPlainExpr, isPlainList_paramVars]
  · split at h
    · exact codecPrimAdaptedBody_plain h
    · cases h

mutual

theorem lowerCodecPrimExpr_plain (bindings : List CodecPrimBinding) (inlineOps : Bool) :
    ∀ e : Expr, isPlainExpr e = true →
      isPlainExpr (lowerCodecPrimExpr bindings inlineOps e) = true
  | .call nm targs xs, h => by
    simp only [isPlainExpr] at h
    have hxs := lowerCodecPrimExprList_plain bindings inlineOps xs h
    simp only [lowerCodecPrimExpr, lowerCodecPrimCall]
    split
    · cases bindings.find? (·.fnName == nm) with
      | none => simp [isPlainExpr, hxs]
      | some b =>
        dsimp only
        split
        · simp [isPlainExpr, hxs]
        · cases hop : codecPrimOpExpr b.op (lowerCodecPrimExprList bindings inlineOps xs) with
          | none => simp [Option.getD, isPlainExpr, hxs]
          | some e' =>
            simp only [Option.getD]
            exact codecPrimOpExpr_plain hop hxs
    · simp [isPlainExpr, hxs]
  | .tuple xs, h | .array xs, h | .construct _ _ _ xs, h | .constructAs _ _ _ xs, h
  | .record _ xs, h | .update _ xs, h | .builtin _ xs, h => by
    simp only [lowerCodecPrimExpr, isPlainExpr] at h ⊢
    exact lowerCodecPrimExprList_plain bindings inlineOps xs h
  | .repeat x _, h | .index x _, h | .slice x _ _, h | .member x _, h | .project x _, h
  | .store x, h | .load x, h | .hint _ x _, h | .neg x, h => by
    simp only [lowerCodecPrimExpr, isPlainExpr] at h ⊢
    exact lowerCodecPrimExpr_plain bindings inlineOps x h
  | .letValue _ x b, h | .binary _ x b, h => by
    simp only [lowerCodecPrimExpr, isPlainExpr, Bool.and_eq_true] at h ⊢
    exact ⟨lowerCodecPrimExpr_plain bindings inlineOps x h.1,
           lowerCodecPrimExpr_plain bindings inlineOps b h.2⟩
  | .matchValue s arms, h => by
    simp only [lowerCodecPrimExpr, isPlainExpr, Bool.and_eq_true] at h ⊢
    exact ⟨lowerCodecPrimExpr_plain bindings inlineOps s h.1,
           lowerCodecPrimArms_plain bindings inlineOps arms h.2⟩
  | .literal _, _ | .var _, _ => rfl
  | .global _ _, h | .control _ _, h => by simp [isPlainExpr] at h

theorem lowerCodecPrimExprList_plain (bindings : List CodecPrimBinding) (inlineOps : Bool) :
    ∀ xs : List Expr, isPlainList xs = true →
      isPlainList (lowerCodecPrimExprList bindings inlineOps xs) = true
  | [], _ => rfl
  | x :: xs, h => by
    simp only [lowerCodecPrimExprList, isPlainList, Bool.and_eq_true] at h ⊢
    exact ⟨lowerCodecPrimExpr_plain bindings inlineOps x h.1,
           lowerCodecPrimExprList_plain bindings inlineOps xs h.2⟩

theorem lowerCodecPrimArms_plain (bindings : List CodecPrimBinding) (inlineOps : Bool) :
    ∀ arms : List (Pat × Expr), isPlainArms arms = true →
      isPlainArms (lowerCodecPrimArms bindings inlineOps arms) = true
  | [], _ => rfl
  | (_, b) :: rest, h => by
    simp only [lowerCodecPrimArms, isPlainArms, Bool.and_eq_true] at h ⊢
    exact ⟨lowerCodecPrimExpr_plain bindings inlineOps b h.1,
           lowerCodecPrimArms_plain bindings inlineOps rest h.2⟩

end

private theorem streamAdaptersIn_plain (k : StreamRepKind) (useIxvm : Bool := false) :
    ∀ g ∈ streamAdaptersIn useIxvm k, isPlainExpr g.body = true := by
  intro g hg
  cases k with
  | byteStream => cases hg
  | dataByteList d =>
    simp only [streamAdaptersIn, List.mem_singleton] at hg
    subst hg
    cases useIxvm with
    | false => exact isPlainExpr_codecDataByteListToStreamBody d u8Ty
    | true => exact WitnessIO.isPlainExpr_dataByteListToStreamBody d.toWitnessIO

private theorem streamAdaptersOut_plain (k : StreamRepKind) (useIxvm : Bool := false) :
    ∀ g ∈ streamAdaptersOut useIxvm k, isPlainExpr g.body = true := by
  intro g hg
  cases k with
  | byteStream => cases hg
  | dataByteList d =>
    simp only [streamAdaptersOut, List.mem_singleton] at hg
    subst hg
    cases useIxvm with
    | false => exact isPlainExpr_codecStreamToDataByteListBody d u8Ty
    | true => exact WitnessIO.isPlainExpr_streamToDataByteListBody d.toWitnessIO

private theorem adaptersForCodecPrimFn_plain (enums : List Aiur.Generic.EnumDecl)
    (b : CodecPrimBinding) (f : Fn) (useIxvm : Bool := false) :
    ∀ g ∈ adaptersForCodecPrimFn enums b f useIxvm, isPlainExpr g.body = true := by
  have hnil : ∀ g ∈ ([] : List Fn), isPlainExpr g.body = true := fun _ h => nomatch h
  have hApp : ∀ {xs ys : List Fn},
      (∀ g ∈ xs, isPlainExpr g.body = true) → (∀ g ∈ ys, isPlainExpr g.body = true) →
      ∀ g ∈ xs ++ ys, isPlainExpr g.body = true := fun hx hy g hg =>
    (List.mem_append.mp hg).elim (hx g) (hy g)
  have hIn : ∀ (o : Option StreamRepKind) (g : Fn),
      g ∈ (match o with | some k => streamAdaptersIn useIxvm k | none => ([] : List Fn)) → isPlainExpr g.body = true := by
    intro o; cases o with | none => exact hnil | some k => exact streamAdaptersIn_plain k useIxvm
  have hOut : ∀ (o : Option StreamRepKind) (g : Fn),
      g ∈ (match o with | some k => streamAdaptersOut useIxvm k | none => ([] : List Fn)) → isPlainExpr g.body = true := by
    intro o; cases o with | none => exact hnil | some k => exact streamAdaptersOut_plain k useIxvm
  intro g hg
  unfold adaptersForCodecPrimFn at hg
  split at hg
  · cases hg
  · split at hg
    · cases hg
    · generalize b.op = op at hg
      generalize f.params = params at hg
      cases op
      · rcases params with _ | ⟨⟨_, ts⟩, _ | _⟩ <;> dsimp only at hg
        · cases hg
        · refine hApp (hIn (findStreamRepKind enums ts)) ?_ g hg
          cases findParseTagNDesc enums f.result with
          | none => exact hnil
          | some td => exact streamAdaptersOut_plain td.restKind useIxvm
        · cases hg
      · rcases params with _ | ⟨⟨_, ts⟩, _ | _⟩ <;> dsimp only at hg
        · cases hg
        · refine hApp (hIn (findStreamRepKind enums ts)) ?_ g hg
          cases findParseTagNDesc enums f.result with
          | none => exact hnil
          | some td =>
            dsimp only
            split
            · exact streamAdaptersOut_plain td.restKind useIxvm
            · exact hnil
        · cases hg
      · rcases params with _ | ⟨⟨_, ts⟩, _ | _⟩ <;> dsimp only at hg
        · cases hg
        · refine hApp (hIn (findStreamRepKind enums ts)) ?_ g hg
          cases findParseTagNDesc enums f.result with
          | none => exact hnil
          | some td =>
            dsimp only
            split
            · exact streamAdaptersOut_plain td.restKind useIxvm
            · exact hnil
        · cases hg
      · rcases params with _ | ⟨⟨_, tn⟩, _ | ⟨⟨_, ts⟩, _ | _⟩⟩ <;> dsimp only at hg
        · cases hg
        · cases hg
        · split at hg
          · cases hg
          · refine hApp (hIn (findStreamRepKind enums ts)) ?_ g hg
            cases findParseTagNDesc enums f.result with
            | none => exact hnil
            | some td => exact streamAdaptersOut_plain td.restKind useIxvm
        · cases hg
      · rcases params with _ | ⟨⟨_, ts⟩, _ | _⟩ <;> dsimp only at hg
        · cases hg
        · refine hApp (hIn (findStreamRepKind enums ts)) ?_ g hg
          cases findParseAddrWordsDesc enums f.result with
          | none => exact hnil
          | some ad => exact streamAdaptersOut_plain ad.restKind useIxvm
        · cases hg
      · rcases params with _ | ⟨⟨_, tn⟩, _ | ⟨⟨_, ts⟩, _ | _⟩⟩ <;> dsimp only at hg
        · cases hg
        · cases hg
        · split at hg
          · cases hg
          · refine hApp (hIn (findStreamRepKind enums ts)) ?_ g hg
            cases findParseBytesDesc enums f.result with
            | none => exact hnil
            | some bd =>
              exact hApp (streamAdaptersOut_plain bd.sliceKind useIxvm) (streamAdaptersOut_plain bd.restKind useIxvm)
        · cases hg
      · rcases params with _ | ⟨⟨_, tn⟩, _ | ⟨⟨_, ts⟩, _ | _⟩⟩ <;> dsimp only at hg
        · cases hg
        · cases hg
        · split at hg
          · cases hg
          · refine hApp (hIn (findStreamRepKind enums ts)) ?_ g hg
            cases findSkipResDesc enums f.result with
            | none => exact hnil
            | some sd => exact streamAdaptersOut_plain sd.restKind useIxvm
        · cases hg
      · rcases params with _ | ⟨⟨_, tw⟩, _ | ⟨⟨_, tt⟩, _ | _⟩⟩ <;> dsimp only at hg
        · cases hg
        · cases hg
        · split at hg
          · cases hg
          · exact hApp (hIn (findStreamRepKind enums tt)) (hOut (findStreamRepKind enums f.result)) g hg
        · cases hg
      · rcases params with _ | ⟨⟨_, tw⟩, _ | ⟨⟨_, tt⟩, _ | _⟩⟩ <;> dsimp only at hg
        · cases hg
        · cases hg
        · split at hg
          · cases hg
          · exact hApp (hIn (findStreamRepKind enums tt)) (hOut (findStreamRepKind enums f.result)) g hg
        · cases hg
      · rcases params with _ | ⟨⟨_, tf⟩, _ | ⟨⟨_, tv⟩, _ | ⟨⟨_, tt⟩, _ | _⟩⟩⟩ <;> dsimp only at hg
        · cases hg
        · cases hg
        · cases hg
        · split at hg
          · cases hg
          · exact hApp (hIn (findStreamRepKind enums tt)) (hOut (findStreamRepKind enums f.result)) g hg
        · cases hg

/-- `lowerCodecPrimFn` preserves `Lower.isPlainExpr = true`. -/
theorem lowerCodecPrimFn_plain (bindings : List CodecPrimBinding) (inlineOps : Bool) {f : Fn}
    (enums : List Aiur.Generic.EnumDecl := []) (splitTagToU32 : Bool := false)
    (useIxvmStreamAdapters : Bool := false)
    (hf : isPlainExpr f.body = true) :
    isPlainExpr (lowerCodecPrimFn bindings inlineOps f enums splitTagToU32 useIxvmStreamAdapters).body = true := by
  unfold lowerCodecPrimFn
  cases bindings.find? (·.fnName == f.name) with
  | none => exact lowerCodecPrimExpr_plain bindings inlineOps f.body hf
  | some b =>
    dsimp only
    cases htp : f.typeParams.isEmpty with
    | true =>
      simp only
      cases hbody : codecPrimOpBody b.op f.params f.result enums splitTagToU32 useIxvmStreamAdapters with
      | some body' => exact codecPrimOpBody_plain hbody
      | none => exact lowerCodecPrimExpr_plain bindings inlineOps f.body hf
    | false => exact lowerCodecPrimExpr_plain bindings inlineOps f.body hf

/-- `lowerCodecPrimOps` (including optional `pruneUnreachable`) preserves
`Lower.isPlainExpr = true` on every surviving function body. -/
theorem lowerCodecPrimOps_plain (cfg : CodecPrimConfig) {fns : List Fn}
    (hfns : ∀ f ∈ fns, isPlainExpr f.body = true) :
    ∀ f ∈ lowerCodecPrimOps cfg fns, isPlainExpr f.body = true := by
  have hcore : ∀ f ∈ lowerCodecPrimOpsCore cfg fns, isPlainExpr f.body = true := by
    intro f hf
    unfold lowerCodecPrimOpsCore at hf
    dsimp only at hf
    split at hf
    · exact hfns f hf
    · rcases List.mem_append.mp hf with hmap | hadapt
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hmap
        exact lowerCodecPrimFn_plain _ _ _ _ _ (hfns g hg)
      · have hraw := mem_dedupFnsByName hadapt
        obtain ⟨g, _, hmem⟩ := List.mem_flatMap.mp hraw
        cases hfind : (activeCodecPrimBindings cfg).find? (·.fnName == g.name) with
        | none => simp [hfind] at hmem
        | some b =>
          simp only [hfind] at hmem
          exact adaptersForCodecPrimFn_plain cfg.enums b g cfg.useIxvmStreamAdapters f hmem
  unfold lowerCodecPrimOps
  split
  · intro f hf
    unfold pruneUnreachable at hf
    exact hcore f (List.mem_filter.mp hf).1
  · exact hcore

private theorem flatMap_eq_nil_of {α β : Type} {f : α → List β} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x = []) → xs.flatMap f = []
  | [], _ => rfl
  | x :: xs, h => by
    simp [List.flatMap_cons, h x List.mem_cons_self,
      flatMap_eq_nil_of (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- With `enums = []`, no adapter functions are demanded. -/
theorem demandedCodecPrimAdapters_nil (active : List CodecPrimBinding) (fns : List Fn)
    (useIxvm : Bool := false) :
    demandedCodecPrimAdapters [] active fns useIxvm = [] := by
  unfold demandedCodecPrimAdapters
  have hflat : (fns.flatMap fun f =>
      match active.find? (·.fnName == f.name) with
      | some b => adaptersForCodecPrimFn [] b f useIxvm
      | none => []) = [] := by
    refine flatMap_eq_nil_of fun f _ => ?_
    cases active.find? (·.fnName == f.name) with
    | none => rfl
    | some b => simp [adaptersForCodecPrimFn]
  rw [hflat]; rfl

private theorem codecPrimOpBody_nil_enums_useIxvm (op : CodecPrimOp)
    (params : List (String × Lower.Ty)) (resultTy : Lower.Ty) (splitTagToU32 u : Bool) :
    codecPrimOpBody op params resultTy [] splitTagToU32 u =
    codecPrimOpBody op params resultTy [] splitTagToU32 false := by
  unfold codecPrimOpBody
  split <;> simp

private theorem lowerCodecPrimFn_nil_enums_useIxvm (bindings : List CodecPrimBinding)
    (inlineOps : Bool) (f : Fn) (splitTagToU32 u : Bool) :
    lowerCodecPrimFn bindings inlineOps f [] splitTagToU32 u =
    lowerCodecPrimFn bindings inlineOps f [] splitTagToU32 false := by
  unfold lowerCodecPrimFn
  cases bindings.find? (·.fnName == f.name) with
  | none => rfl
  | some b =>
    dsimp only
    split
    · rw [codecPrimOpBody_nil_enums_useIxvm]
    · rfl

/-- When `cfg.enums = []`, `lowerCodecPrimOpsCore` appends no adapters and maps
`lowerCodecPrimFn` with `enums := []`. -/
theorem lowerCodecPrimOpsCore_nil_enums {cfg : CodecPrimConfig} (h : cfg.enums = [])
    (fns : List Fn) :
    lowerCodecPrimOpsCore cfg fns =
      let active := activeCodecPrimBindings cfg
      if active.isEmpty then fns
      else fns.map (fun f => lowerCodecPrimFn active cfg.inlineOps f [] cfg.splitTagToU32) := by
  unfold lowerCodecPrimOpsCore
  rw [h]
  dsimp only
  split
  · rfl
  · rw [demandedCodecPrimAdapters_nil _ _ cfg.useIxvmStreamAdapters, List.append_nil]
    exact List.map_congr_left fun f _ => lowerCodecPrimFn_nil_enums_useIxvm _ _ f _ _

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

theorem checkCodecPrimLinkedWorld_sound {F : Type} [Field F] [DecidableEq F]
    {s : Aiur.Generic.Source F} {lp : LoweredProgram} {aliasSpec? : Option AliasSpec}
    (h : checkCodecPrimLinkedWorld s lp aliasSpec? = true) :
    checkCompressionWorld s lp aliasSpec? = true ∧
    (usesCodecPrimLibrary lp.program.functions = true → checkCodecPrimWorld s = true) := by
  unfold checkCodecPrimLinkedWorld at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  refine ⟨h.1, fun hu => ?_⟩
  rcases h.2 with h0 | h1
  · exact absurd hu (by simp [h0])
  · exact h1

/-! ## Section 5: Certified Per-Op & Whole-Program Backward Soundness -/

section PerOpSoundness

variable {F : Type} [Field F] [DecidableEq F]

/-- Canonical mathematical specification of every `CodecPrimOp` on its canonical Formal Aiur
arguments `args`, input heap `h`, output value `r`, and output heap `h'`. -/
def CodecPrimOpSpec (F : Type) [Field F] :
    CodecPrimOp → Heap F → Heap F → List (SourceValue F) → SourceValue F → Prop
  | .readTag0, h, h', args, r =>
    ∀ bs sPtr, args = [sPtr] → ByteStreamRel h bs sPtr →
      h' = h ∧
      match decodeTagN0 bs with
      | some (v, restBs) =>
        v < u64Limit ∧ ∃ restPtr, ByteStreamRel h restBs restPtr ∧
          r = .tuple [.field (1 : F), .field ((split56 v).1 : F), .field ((split56 v).2 : F), restPtr]
      | none => r = .tuple [.field (0 : F), .field (0 : F), .field (0 : F), sPtr]
  | .readTag2, h, h', args, r =>
    ∀ bs sPtr, args = [sPtr] → ByteStreamRel h bs sPtr →
      h' = h ∧
      match decodeTagN2 bs with
      | some (flag, v, restBs) =>
        flag < 4 ∧ v < u64Limit ∧ ∃ restPtr, ByteStreamRel h restBs restPtr ∧
          r = .tuple [.field (1 : F), .field (flag : F),
                      .field ((split56 v).1 : F), .field ((split56 v).2 : F), restPtr]
      | none => r = .tuple [.field (0 : F), .field (0 : F), .field (0 : F), .field (0 : F), sPtr]
  | .readTag4, h, h', args, r =>
    ∀ bs sPtr, args = [sPtr] → ByteStreamRel h bs sPtr →
      h' = h ∧
      match decodeTagN4 bs with
      | some (flag, v, restBs) =>
        flag < 16 ∧ v < u64Limit ∧ ∃ restPtr, ByteStreamRel h restBs restPtr ∧
          r = .tuple [.field (1 : F), .field (flag : F),
                      .field ((split56 v).1 : F), .field ((split56 v).2 : F), restPtr]
      | none => r = .tuple [.field (0 : F), .field (0 : F), .field (0 : F), .field (0 : F), sPtr]
  | .readU64Le, h, h', args, r =>
    ∀ (n : Nat) bs sPtr, args = [.field (n : F), sPtr] → n < natLimit → ByteStreamRel h bs sPtr →
      h' = h ∧
      match decodeU64LE n bs with
      | some (v, restBs) =>
        v < u64Limit ∧ ∃ restPtr, ByteStreamRel h restBs restPtr ∧
          r = .tuple [.field (1 : F), .field ((split56 v).1 : F), .field ((split56 v).2 : F), restPtr]
      | none => r = .tuple [.field (0 : F), .field (0 : F), .field (0 : F), sPtr]
  | .readAddr32, h, h', args, r =>
    ∀ bs sPtr, args = [sPtr] → ByteStreamRel h bs sPtr →
      h' = h ∧
      match decodeAddr32 bs with
      | some (ws, restBs) =>
        ws.length = 8 ∧ (∀ x ∈ ws, x < 4294967296) ∧
        ∃ restPtr, ByteStreamRel h restBs restPtr ∧
          r = .tuple [.field (1 : F), .tuple (ws.map fun x => .field (x : F)), restPtr]
      | none => r = .tuple [.field (0 : F), .tuple (List.replicate 8 (.field (0 : F))), sPtr]
  | .readBytesSlice, h, h', args, r =>
    ∀ (n : Nat) bs sPtr, args = [.field (n : F), sPtr] → n < natLimit → ByteStreamRel h bs sPtr →
      Heap.Extends h h' ∧
      match takeBytesSlice n bs with
      | some (sliceBs, restBs) =>
        ∃ slicePtr restPtr, ByteStreamRel h' sliceBs slicePtr ∧ ByteStreamRel h' restBs restPtr ∧
          r = .tuple [.field (1 : F), slicePtr, restPtr]
      | none =>
        ∃ emptyPtr, ByteStreamRel h' [] emptyPtr ∧ r = .tuple [.field (0 : F), emptyPtr, sPtr]
  | .skipBytesN, h, h', args, r =>
    ∀ (n : Nat) bs sPtr, args = [.field (n : F), sPtr] → n < natLimit → ByteStreamRel h bs sPtr →
      h' = h ∧
      match skipBytesN n bs with
      | some restBs => ∃ restPtr, ByteStreamRel h restBs restPtr ∧ r = .tuple [.field (1 : F), restPtr]
      | none => r = .tuple [.field (0 : F), sPtr]
  | .writeU32Le, h, h', args, r =>
    ∀ tailBs vw tailPtr, args = [vw, tailPtr] → ByteStreamRel h tailBs tailPtr →
      ∃ n : Nat, n < 4294967296 ∧ vw = .field (n : F) ∧
        Heap.Extends h h' ∧ ByteStreamRel h' (encodeU32LE n ++ tailBs) r
  | .writeTag0, h, h', args, r =>
    ∀ tailBs vv tailPtr, args = [vv, tailPtr] → ByteStreamRel h tailBs tailPtr →
      ∃ v : Nat, v < natLimit ∧ vv = .field (v : F) ∧
        Heap.Extends h h' ∧ ByteStreamRel h' (encodeTagN0 v ++ tailBs) r
  | .writeTag4, h, h', args, r =>
    ∀ tailBs vflag vv tailPtr, args = [vflag, vv, tailPtr] → ByteStreamRel h tailBs tailPtr →
      ∃ flag v : Nat, flag < 16 ∧ v < natLimit ∧ vflag = .field (flag : F) ∧ vv = .field (v : F) ∧
        Heap.Extends h h' ∧ ByteStreamRel h' (encodeTagN4 flag v ++ tailBs) r

/-- **Certified Per-Op Soundness**: any `EvalFn` derivation of `op.qualifiedCall` in a world
satisfying `CodecPrimSpec.CodecPrimContracts` obeys `CodecPrimOpSpec` for all 10 ops! -/
theorem evalFn_codecPrimOp_sound {world : World F} (c : CodecPrimContracts world)
    {op : CodecPrimOp} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn world op.qualifiedCall args h r h') :
    CodecPrimOpSpec F op h h' args r := by
  cases op with
  | readTag0 =>
    intro bs sPtr hEq hbs; subst hEq; exact c.read_tag0 bs sPtr h r h' hbs ev
  | readTag2 =>
    intro bs sPtr hEq hbs; subst hEq; exact c.read_tag2 bs sPtr h r h' hbs ev
  | readTag4 =>
    intro bs sPtr hEq hbs; subst hEq; exact c.read_tag4 bs sPtr h r h' hbs ev
  | readU64Le =>
    intro n bs sPtr hEq hn hbs; subst hEq; exact c.read_u64_le n bs sPtr h r h' hn hbs ev
  | readAddr32 =>
    intro bs sPtr hEq hbs; subst hEq; exact c.read_addr32 bs sPtr h r h' hbs ev
  | readBytesSlice =>
    intro n bs sPtr hEq hn hbs; subst hEq; exact c.read_bytes_slice n bs sPtr h r h' hn hbs ev
  | skipBytesN =>
    intro n bs sPtr hEq hn hbs; subst hEq; exact c.skip_bytes_n n bs sPtr h r h' hn hbs ev
  | writeU32Le =>
    intro tailBs vw tailPtr hEq htail; subst hEq; exact c.write_u32_le tailBs vw tailPtr h r h' htail ev
  | writeTag0 =>
    intro tailBs vv tailPtr hEq htail; subst hEq; exact c.write_tag0 tailBs vv tailPtr h r h' htail ev
  | writeTag4 =>
    intro tailBs vflag vv tailPtr hEq htail; subst hEq; exact c.write_tag4 tailBs vflag vv tailPtr h r h' htail ev

end PerOpSoundness

section WholeProgramBackward

variable {F : Type} [Field F] [DecidableEq F]

/-- Per-binding backward simulation contract connecting a verified `IxCodec` chip derivation
in `wOrig` back to the pre-intrinsic lowered function `Prog::<b.fnName>` in `wOrig`. -/
structure CodecPrimBindingSpec (wOrig : World F) (b : CodecPrimBinding) : Prop where
  noColon : hasDoubleColon b.fnName.toList = false
  canonical : ∀ args h h' r,
    args.length = b.op.arity →
    EvalFn wOrig b.op.qualifiedCall args h r h' →
    CodecPrimOpSpec F b.op h h' args r →
    EvalFn wOrig (qualified b.fnName) args h r h'

/-- Whole-program semantic hypothesis for `lowerCodecPrimOps`: `wOrig` satisfies
`CodecPrimContracts` whenever `bindings` is non-empty, and every bound function simulates
its verified `IxCodec` chip. -/
structure CodecPrimIntrinsicWorld (wOrig : World F) (bindings : List CodecPrimBinding) : Prop where
  contracts : bindings ≠ [] → CodecPrimContracts wOrig
  bindings_ok : ∀ b ∈ bindings, CodecPrimBindingSpec wOrig b

private theorem evalArgs_length_eq {world : World F} {types : Types} {locals : Environment F Nat} :
    ∀ {es : List (Aiur.Generic.Expr F)} {h h' : Heap F} {vs : List (SourceValue F)},
      EvalArgs world types locals es h vs h' → vs.length = es.length
  | [], _, _, _, .nil => rfl
  | _ :: _, _, _, _ :: _, .cons _ evt => by simp [evalArgs_length_eq evt]

private theorem evalArgs_lift_forall2 {world : World F} {locals : Environment F Nat}
    {xs xs' : List Expr}
    (hf : List.Forall₂ (fun x x' =>
      ∀ h h' r,
        EvalExpr world [] locals (qualifyExprF F x') h r h' →
        EvalExpr world [] locals (qualifyExprF F x) h r h') xs xs')
    {h h' : Heap F} {vs : List (SourceValue F)}
    (ev : EvalArgs world [] locals (xs'.map (qualifyExprF F)) h vs h') :
    EvalArgs world [] locals (xs.map (qualifyExprF F)) h vs h' := by
  induction hf generalizing h h' vs with
  | nil => cases ev; exact .nil
  | cons hx _ ih =>
    cases ev with
    | cons evh evt => exact .cons (hx _ _ _ evh) (ih evt)

private theorem selectArm_lift_backward {world : World F} {h : Heap F} {v : SourceValue F}
    {arms arms' : List (Pat × Expr)}
    (hf : List.Forall₂ (fun a a' => a.1 = a'.1 ∧
      ∀ bs h1 h2 r,
        EvalExpr world [] bs (qualifyExprF F a'.2) h1 r h2 →
        EvalExpr world [] bs (qualifyExprF F a.2) h1 r h2) arms arms')
    {bs : Environment F Nat} {body' : Aiur.Generic.Expr F}
    (hsel : SourceSemantics.selectArm world [] h v
      (arms'.map fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) = .ok (some (bs, body'))) :
    ∃ body : Aiur.Generic.Expr F,
      SourceSemantics.selectArm world [] h v
        (arms.map fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) = .ok (some (bs, body)) ∧
      (∀ locals h1 h2 r,
        EvalExpr world [] locals body' h1 r h2 →
        EvalExpr world [] locals body h1 r h2) := by
  induction hf with
  | nil => simp [SourceSemantics.selectArm, pure, Except.pure] at hsel
  | cons ha _ ih =>
    simp only [List.map_cons, SourceSemantics.selectArm, bind, Except.bind] at hsel ⊢
    rw [ha.1]
    cases hm : world.matchPattern [] h (qualifyPatF F _) v with
    | error _ => simp [hm] at hsel
    | ok opt =>
      simp only [hm] at hsel ⊢
      cases opt with
      | some bs' =>
        simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hsel
        obtain ⟨rfl, rfl⟩ := hsel
        exact ⟨_, rfl, fun locals h1 h2 r ev => ha.2 locals h1 h2 r ev⟩
      | none => exact ih hsel

private theorem find_zip_nodup_mem {α : Type} :
    ∀ {ks : List String} {vs : List α}, ks.Nodup → ks.length = vs.length →
      ∀ {k : String} {v : α}, (k, v) ∈ ks.zip vs →
      (ks.zip vs).find? (·.1 == k) = some (k, v)
  | [], _, _, _, _, _, hm => by simp at hm
  | _ :: _, [], _, hlen, _, _, _ => by simp at hlen
  | k0 :: ks, v0 :: vs, hnd, hlen, k, v, hm => by
    simp only [List.nodup_cons] at hnd
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | htl
    · simp
    · have hkmem : k ∈ ks := (List.of_mem_zip htl).1
      have hne : k0 ≠ k := fun heq => hnd.1 (heq ▸ hkmem)
      simp only [List.zip_cons_cons, List.find?_cons, beq_false_of_ne hne]
      exact find_zip_nodup_mem hnd.2 hlen htl

private theorem evalArgs_paramVars_inv {world : World F} {locals : Environment F Nat} :
    ∀ {ks : List String} {vs : List (SourceValue F)} {h h' : Heap F} {out : List (SourceValue F)},
      (∀ k v, (k, v) ∈ ks.zip vs → locals.find? (·.1 == k) = some (k, v)) →
      ks.length = vs.length →
      EvalArgs world [] locals (ks.map fun k => .var k) h out h' →
      out = vs ∧ h' = h
  | [], [], _, _, _, _, _, ev => by cases ev; exact ⟨rfl, rfl⟩
  | [], _ :: _, _, _, _, _, hlen, _ | _ :: _, [], _, _, _, _, hlen, _ => by simp at hlen
  | k :: ks, v :: vs, _, _, _, hlook, hlen, ev => by
    cases ev with
    | cons ev1 evRest =>
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (hlook k v (by simp)) ev1
      obtain ⟨rfl, rfl⟩ := evalArgs_paramVars_inv
        (fun k' v' hm => hlook k' v' (List.mem_cons_of_mem _ hm))
        (by simpa using hlen) evRest
      exact ⟨rfl, rfl⟩

mutual

/-- Expression-level backward simulation for `lowerCodecPrimExpr`. -/
theorem evalExpr_lowerCodecPrimExpr_backward {wOrig : World F}
    {bindings : List CodecPrimBinding} {inlineOps : Bool}
    (hspec : CodecPrimIntrinsicWorld wOrig bindings) :
    ∀ (e : Expr) (locals : Environment F Nat) (h h' : Heap F) (r : SourceValue F),
      EvalExpr wOrig [] locals (qualifyExprF F (lowerCodecPrimExpr bindings inlineOps e)) h r h' →
      EvalExpr wOrig [] locals (qualifyExprF F e) h r h'
  | .call nm targs xs, locals, h, h', r, ev => by
    have hxsF := evalExpr_lowerCodecPrimExprList_forall2 (inlineOps := inlineOps) hspec xs locals
    simp only [lowerCodecPrimExpr, lowerCodecPrimCall] at ev
    by_cases hcond : (inlineOps && targs == some []) = true
    · simp only [hcond, ↓reduceIte] at ev
      have htEq : targs = some [] := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond; exact hcond.2
      subst htEq
      cases hfind : bindings.find? (·.fnName == nm) with
      | none =>
        rw [hfind] at ev
        simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, Option.map_some,
          map_qualifyExprF] at ev ⊢
        obtain ⟨vs, hm, eva, hcal⟩ := evalExpr_call_inv ev
        exact .call (evalArgs_lift_forall2 hxsF eva) hcal
      | some b =>
        rw [hfind] at ev; dsimp only at ev
        by_cases hci : b.canInline = true
        · simp only [hci, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ev
          cases hop : codecPrimOpExpr b.op (lowerCodecPrimExprList bindings inlineOps xs) with
          | none =>
            rw [hop] at ev
            simp only [Option.getD, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
              Option.map_some, map_qualifyExprF] at ev ⊢
            obtain ⟨vs, hm, eva, hcal⟩ := evalExpr_call_inv ev
            exact .call (evalArgs_lift_forall2 hxsF eva) hcal
          | some e' =>
            rw [hop] at ev; simp only [Option.getD] at ev
            unfold codecPrimOpExpr at hop
            split at hop
            · next har =>
              injection hop with hEq; subst hEq
              simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, Option.map_some,
                qualifyName_codecPrimOp, map_qualifyExprF] at ev
              obtain ⟨vs, hm, eva, hcal⟩ := evalExpr_call_inv ev
              have eva' := evalArgs_lift_forall2 hxsF eva
              have hbMem : b ∈ bindings := List.mem_of_find?_eq_some hfind
              have hneNil : bindings ≠ [] := List.ne_nil_of_mem hbMem
              have hbNm : b.fnName = nm := by
                have := List.find?_some hfind; simpa [beq_iff_eq] using this
              have hvsLen : vs.length = b.op.arity := by
                have h1 : vs.length = (lowerCodecPrimExprList bindings inlineOps xs).length := by
                  have := evalArgs_length_eq eva; simpa using this
                rw [h1]; exact beq_iff_eq.mp har
              have hopSpec := evalFn_codecPrimOp_sound (hspec.contracts hneNil) hcal
              have hbSpec := hspec.bindings_ok b hbMem
              have hOrigCall := hbSpec.canonical vs hm h' r hvsLen hcal hopSpec
              have hInstB : instanceName [] (qualifyName b.fnName) (some []) = qualified b.fnName := by
                rw [qualifyName_eq_of_no_colon hbSpec.noColon]; simp [instanceName, Instance.symbol]
              simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, Option.map_some, List.map,
                map_qualifyExprF, ← hbNm]
              exact .call eva' (by rw [hInstB]; exact hOrigCall)
            · cases hop
        · simp only [Bool.eq_false_iff.mpr hci, Bool.not_false, ↓reduceIte] at ev
          simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, Option.map_some,
            map_qualifyExprF] at ev ⊢
          obtain ⟨vs, hm, eva, hcal⟩ := evalExpr_call_inv ev
          exact .call (evalArgs_lift_forall2 hxsF eva) hcal
    · simp only [Bool.eq_false_iff.mpr hcond, Bool.false_eq_true, ↓reduceIte] at ev
      simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyExprF] at ev ⊢
      cases ev with
      | call eva hcal => exact .call (evalArgs_lift_forall2 hxsF eva) hcal
  | .tuple xs, locals, h, h', r, ev => by
    simp only [lowerCodecPrimExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyExprF] at ev ⊢
    cases ev with
    | tuple ea => exact .tuple (evalArgs_lift_forall2 (evalExpr_lowerCodecPrimExprList_forall2 hspec xs locals) ea)
  | .array xs, locals, h, h', r, ev => by
    simp only [lowerCodecPrimExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyExprF] at ev ⊢
    cases ev with
    | array ea => exact .array (evalArgs_lift_forall2 (evalExpr_lowerCodecPrimExprList_forall2 hspec xs locals) ea)
  | .construct ty targs nm xs, locals, h, h', r, ev => by
    simp only [lowerCodecPrimExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyExprF] at ev ⊢
    cases ev with
    | construct ea =>
      exact .construct (evalArgs_lift_forall2 (evalExpr_lowerCodecPrimExprList_forall2 hspec xs locals) ea)
  | .constructAs ty targs nm xs, locals, h, h', r, ev => by
    simp only [lowerCodecPrimExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyExprF] at ev ⊢
    cases ev with
    | constructAs ea =>
      exact .constructAs (evalArgs_lift_forall2 (evalExpr_lowerCodecPrimExprList_forall2 hspec xs locals) ea)
  | .record ty fs, locals, h, h', r, ev => by
    simp only [lowerCodecPrimExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyExprF] at ev ⊢
    cases ev with
    | record ea =>
      exact .record (evalArgs_lift_forall2 (evalExpr_lowerCodecPrimExprList_forall2 hspec fs locals) ea)
  | .update ty fs, locals, h, h', r, ev => by
    simp only [lowerCodecPrimExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyExprF] at ev ⊢
    cases ev with
    | update ea hu =>
      exact .update (evalArgs_lift_forall2 (evalExpr_lowerCodecPrimExprList_forall2 hspec fs locals) ea) hu
  | .builtin op xs, locals, h, h', r, ev => by
    simp only [lowerCodecPrimExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyExprF] at ev ⊢
    cases ev with
    | builtin ea ha =>
      exact .builtin (evalArgs_lift_forall2 (evalExpr_lowerCodecPrimExprList_forall2 hspec xs locals) ea) ha
  | .repeat x n, locals, h, h', r, ev => by
    simp only [lowerCodecPrimExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | «repeat» evx => exact .«repeat» (evalExpr_lowerCodecPrimExpr_backward hspec x locals _ _ _ evx)
  | .index x i, locals, h, h', r, ev => by
    simp only [lowerCodecPrimExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | index evx hp => exact .index (evalExpr_lowerCodecPrimExpr_backward hspec x locals _ _ _ evx) hp
  | .slice x a b, locals, h, h', r, ev => by
    simp only [lowerCodecPrimExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | slice evx hs => exact .slice (evalExpr_lowerCodecPrimExpr_backward hspec x locals _ _ _ evx) hs
  | .member x f, locals, h, h', r, ev => by
    simp only [lowerCodecPrimExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | member evx hm => exact .member (evalExpr_lowerCodecPrimExpr_backward hspec x locals _ _ _ evx) hm
  | .project x i, locals, h, h', r, ev => by
    simp only [lowerCodecPrimExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | project evx hp => exact .project (evalExpr_lowerCodecPrimExpr_backward hspec x locals _ _ _ evx) hp
  | .store x, locals, h, h', r, ev => by
    simp only [lowerCodecPrimExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | store evx => exact .store (evalExpr_lowerCodecPrimExpr_backward hspec x locals _ _ _ evx)
  | .load x, locals, h, h', r, ev => by
    simp only [lowerCodecPrimExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | load evx hl => exact .load (evalExpr_lowerCodecPrimExpr_backward hspec x locals _ _ _ evx) hl
  | .hint ty x ch, locals, h, h', r, ev => by
    simp only [lowerCodecPrimExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | hint evx ht => exact .hint (evalExpr_lowerCodecPrimExpr_backward hspec x locals _ _ _ evx) ht
  | .neg x, locals, h, h', r, ev => by
    simp only [lowerCodecPrimExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | neg evx ho => exact .neg (evalExpr_lowerCodecPrimExpr_backward hspec x locals _ _ _ evx) ho
  | .binary op x y, locals, h, h', r, ev => by
    simp only [lowerCodecPrimExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | binary evl evr ho =>
      exact .binary (evalExpr_lowerCodecPrimExpr_backward hspec x locals _ _ _ evl)
        (evalExpr_lowerCodecPrimExpr_backward hspec y locals _ _ _ evr) ho
  | .letValue pat x b, locals, h, h', r, ev => by
    simp only [lowerCodecPrimExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | letValue evx hm evb =>
      exact .letValue (evalExpr_lowerCodecPrimExpr_backward hspec x locals _ _ _ evx) hm
        (evalExpr_lowerCodecPrimExpr_backward hspec b _ _ _ _ evb)
  | .matchValue s arms, locals, h, h', r, ev => by
    simp only [lowerCodecPrimExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyArmsF] at ev ⊢
    cases ev with
    | matchValue evs hsel evbr =>
      obtain ⟨body, hsel', hbr⟩ :=
        selectArm_lift_backward (evalExpr_lowerCodecPrimArms_forall2 hspec arms) hsel
      exact .matchValue (evalExpr_lowerCodecPrimExpr_backward hspec s locals _ _ _ evs)
        hsel' (hbr _ _ _ _ evbr)
  | .literal _, _, _, _, _, ev => ev
  | .var _, _, _, _, _, ev => ev
  | .global _ _, _, _, _, _, ev => ev
  | .control _ _, _, _, _, _, ev => ev

theorem evalExpr_lowerCodecPrimExprList_forall2 {wOrig : World F}
    {bindings : List CodecPrimBinding} {inlineOps : Bool}
    (hspec : CodecPrimIntrinsicWorld wOrig bindings) :
    ∀ (xs : List Expr) (locals : Environment F Nat),
      List.Forall₂ (fun x x' =>
        ∀ h h' r,
          EvalExpr wOrig [] locals (qualifyExprF F x') h r h' →
          EvalExpr wOrig [] locals (qualifyExprF F x) h r h')
        xs (lowerCodecPrimExprList bindings inlineOps xs)
  | [], _ => .nil
  | x :: xs, locals =>
    .cons (fun h h' r ev => evalExpr_lowerCodecPrimExpr_backward hspec x locals h h' r ev)
      (evalExpr_lowerCodecPrimExprList_forall2 hspec xs locals)

theorem evalExpr_lowerCodecPrimArms_forall2 {wOrig : World F}
    {bindings : List CodecPrimBinding} {inlineOps : Bool}
    (hspec : CodecPrimIntrinsicWorld wOrig bindings) :
    ∀ (arms : List (Pat × Expr)),
      List.Forall₂ (fun a a' => a.1 = a'.1 ∧
        ∀ bs h1 h2 r,
          EvalExpr wOrig [] bs (qualifyExprF F a'.2) h1 r h2 →
          EvalExpr wOrig [] bs (qualifyExprF F a.2) h1 r h2)
        arms (lowerCodecPrimArms bindings inlineOps arms)
  | [] => .nil
  | (_, b) :: rest =>
    .cons ⟨rfl, fun bs h1 h2 r ev => evalExpr_lowerCodecPrimExpr_backward hspec b bs h1 h2 r ev⟩
      (evalExpr_lowerCodecPrimArms_forall2 hspec rest)

end

/-- Function-level backward simulation for `lowerCodecPrimFn` (canonical zero-copy ABI). -/
theorem evalExpr_lowerCodecPrimFn_backward {wOrig : World F}
    {bindings : List CodecPrimBinding} {inlineOps : Bool} {splitTagToU32 : Bool}
    (hspec : CodecPrimIntrinsicWorld wOrig bindings)
    {f : Fn}
    (hOrigHas : WorldHasFn wOrig (qualified f.name) (f.params.map Prod.fst) (qualifyExprF F f.body))
    (hOrigPlain : isPlainExpr f.body = true)
    (hnd : (f.params.map Prod.fst).Nodup)
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hlen : args.length = f.params.length)
    (ev : EvalExpr wOrig [] ((f.params.map Prod.fst).zip args)
      (qualifyExprF F (lowerCodecPrimFn bindings inlineOps f [] splitTagToU32).body) h r h') :
    EvalExpr wOrig [] ((f.params.map Prod.fst).zip args) (qualifyExprF F f.body) h r h' := by
  have hplainQ : isPlainExpr (qualifyExprF F f.body) = true := by
    rw [isPlainExpr_qualifyExprF]; exact hOrigPlain
  unfold lowerCodecPrimFn at ev
  cases hfind : bindings.find? (·.fnName == f.name) with
  | none =>
    rw [hfind] at ev
    exact evalExpr_lowerCodecPrimExpr_backward hspec f.body _ h h' r ev
  | some b =>
    rw [hfind] at ev
    dsimp only at ev
    by_cases htp : f.typeParams.isEmpty = true
    · simp only [htp, ↓reduceIte] at ev
      cases hbody : codecPrimOpBody b.op f.params f.result [] splitTagToU32 with
      | none =>
        rw [hbody] at ev
        exact evalExpr_lowerCodecPrimExpr_backward hspec f.body _ h h' r ev
      | some body' =>
        rw [hbody] at ev
        have hbMem : b ∈ bindings := List.mem_of_find?_eq_some hfind
        have hneNil : bindings ≠ [] := List.ne_nil_of_mem hbMem
        have hbNm : b.fnName = f.name := by
          have := List.find?_some hfind; simpa [beq_iff_eq] using this
        have hbSpec := hspec.bindings_ok b hbMem
        unfold codecPrimOpBody at hbody
        split at hbody
        · next hcanon =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hcanon
          injection hbody with hEq; subst hEq
          have hlenMap : (f.params.map Prod.fst).length = args.length := by simp [hlen]
          have hlook : ∀ k v, (k, v) ∈ (f.params.map Prod.fst).zip args →
              ((f.params.map Prod.fst).zip args).find? (·.1 == k) = some (k, v) :=
            fun _ _ hm => find_zip_nodup_mem hnd hlenMap hm
          simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, Option.map_some,
            qualifyName_codecPrimOp, map_qualifyExprF] at ev
          obtain ⟨vals, hm, eva, hcal⟩ := evalExpr_call_inv ev
          have hmapEq : ((f.params.map fun p => vE p.1).map (qualifyExprF F)) =
              (f.params.map Prod.fst).map fun k => .var k := by
            simp [List.map_map, Function.comp_def, qualifyExprF, qualifyExpr, vE, Aiur.Generic.Expr.map]
          rw [hmapEq] at eva
          obtain ⟨rfl, rfl⟩ := evalArgs_paramVars_inv hlook hlenMap eva
          have har : vals.length = b.op.arity := by
            have hpLen : f.params.length = b.op.arity := by
              have := congrArg List.length hcanon.1
              simp only [List.length_map, CodecPrimOp.canonicalParamTys_length] at this
              exact this
            exact hlen.trans hpLen
          have hopSpec := evalFn_codecPrimOp_sound (hspec.contracts hneNil) hcal
          have hfnOrig : EvalFn wOrig (qualified f.name) vals hm r h' := by
            rw [← hbNm]; exact hbSpec.canonical vals hm h' r har hcal hopSpec
          exact (evalFn_plain_inv hOrigHas hplainQ hfnOrig).2
        · simp at hbody
    · simp only [Bool.eq_false_iff.mpr htp, Bool.false_eq_true, ↓reduceIte] at ev
      exact evalExpr_lowerCodecPrimExpr_backward hspec f.body _ h h' r ev

private theorem lowerCodecPrimFn_name_params (bindings : List CodecPrimBinding)
    (inlineOps : Bool) (splitTagToU32 : Bool) (f : Fn) :
    (lowerCodecPrimFn bindings inlineOps f [] splitTagToU32).name = f.name ∧
    (lowerCodecPrimFn bindings inlineOps f [] splitTagToU32).params = f.params := by
  unfold lowerCodecPrimFn
  cases bindings.find? (·.fnName == f.name) with
  | none => exact ⟨rfl, rfl⟩
  | some b =>
    dsimp only
    split
    · split <;> exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩

/-- **Program-Level Backward Soundness for `lowerCodecPrimOpsCore`** over arbitrary
`[Field F] [DecidableEq F]`: every `EvalFn` derivation in the codec-linked world `wOpt`
simulates backward to `EvalFn` in the pre-intrinsic world `wOrig`. -/
theorem lowerCodecPrimOpsCore_backward {wOpt wOrig : World F}
    {cfg : CodecPrimConfig} {fns : List Fn}
    (hNoEnums : cfg.enums = [])
    (haux : SameAuxWorld wOpt wOrig)
    (hndNames : (fns.map (·.name)).Nodup)
    (hndParams : ∀ f ∈ fns, (f.params.map Prod.fst).Nodup)
    (hPlain : ∀ f ∈ fns, isPlainExpr f.body = true)
    (hOptHas : WorldHasFns wOpt (lowerCodecPrimOpsCore cfg fns))
    (hOrigHas : WorldHasFns wOrig fns)
    (hOrigProv : WorldProvidesFns wOrig fns)
    (hExt : ∀ nm args res,
      (∀ f' ∈ lowerCodecPrimOpsCore cfg fns, qualified f'.name ≠ nm) →
      wOpt.prepare nm args = .ok res → wOrig.prepare nm args = .ok res)
    (hspec : CodecPrimIntrinsicWorld wOrig (activeCodecPrimBindings cfg))
    {nm : String} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn wOpt nm args h r h') :
    EvalFn wOrig nm args h r h' := by
  rw [lowerCodecPrimOpsCore_nil_enums hNoEnums] at hOptHas hExt
  dsimp only at hOptHas hExt
  by_cases hempty : (activeCodecPrimBindings cfg).isEmpty = true
  · simp only [hempty, ↓reduceIte] at hOptHas hExt
    have hsub : WorldSub wOpt wOrig := by
      refine ⟨haux, fun nm' args' res hprep => ?_⟩
      by_cases hex : ∃ f ∈ fns, qualified f.name = nm'
      · obtain ⟨f, hf, rfl⟩ := hex
        rcases res with ⟨types, locals, body⟩
        obtain ⟨rfl, hlen, rfl, rfl⟩ := hOptHas f hf args' types locals body hprep
        exact hOrigProv f hf args' hlen
      · exact hExt nm' args' res (fun f hf heq => hex ⟨f, hf, heq⟩) hprep
    exact evalFn_of_worldSub hsub ev
  · have he : (activeCodecPrimBindings cfg).isEmpty = false := Bool.eq_false_iff.mpr hempty
    simp only [he, Bool.false_eq_true, ↓reduceIte] at hOptHas hExt
    set active := activeCodecPrimBindings cfg
    have hrel : List.Forall₂ (fun f f' => f'.name = f.name ∧ f'.params = f.params)
        fns (fns.map fun f => lowerCodecPrimFn active cfg.inlineOps f [] cfg.splitTagToU32) := by
      rw [List.forall₂_map_right_iff]
      exact List.forall₂_same.mpr fun f _ => lowerCodecPrimFn_name_params active cfg.inlineOps cfg.splitTagToU32 f
    have hPlainOpt : ∀ f' ∈ fns.map (fun f => lowerCodecPrimFn active cfg.inlineOps f [] cfg.splitTagToU32),
        isPlainExpr f'.body = true := by
      intro f' hf'
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'
      exact lowerCodecPrimFn_plain active cfg.inlineOps [] cfg.splitTagToU32 false (hPlain f hf)
    have hUnique : ∀ f g, f ∈ fns → g ∈ fns → f.name = g.name → f = g := by
      clear hrel hPlainOpt hOptHas hOrigHas hOrigProv hExt hspec ev haux hndParams hPlain hempty he hNoEnums
      induction fns with
      | nil => intro _ _ hf; cases hf
      | cons hd tl ih =>
        simp only [List.map_cons, List.nodup_cons] at hndNames
        intro f g hf hg hnm
        rcases List.mem_cons.mp hf with rfl | hft <;> rcases List.mem_cons.mp hg with rfl | hgt
        · rfl
        · exfalso; exact hndNames.1 (hnm ▸ List.mem_map.mpr ⟨g, hgt, rfl⟩)
        · exfalso; exact hndNames.1 (hnm.symm ▸ List.mem_map.mpr ⟨f, hft, rfl⟩)
        · exact ih hndNames.2 f g hft hgt hnm
    refine world_transformBodies_backward haux hrel hOptHas hOrigProv hExt hPlainOpt ?_ ev
    intro f f' hf hf' hnm _ args' h1 r1 h2 hlen evBody
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf'
    have hgnm : g.name = f.name :=
      (lowerCodecPrimFn_name_params active cfg.inlineOps cfg.splitTagToU32 g).1.symm.trans hnm
    have hgf : g = f := hUnique g f hg hf hgnm
    subst hgf
    exact evalExpr_lowerCodecPrimFn_backward hspec (hOrigHas g hg) (hPlain g hg)
      (hndParams g hg) hlen evBody

/-- **End-to-End Whole-Program Backward Soundness for `lowerCodecPrimOps` + `pruneUnreachable`**
over arbitrary `[Field F] [DecidableEq F]`. -/
theorem lowerCodecPrimOps_backward {wPruned wMid wOrig : World F}
    {cfg : CodecPrimConfig} {fns : List Fn}
    (hNoEnums : cfg.enums = [])
    (hauxPM : SameAuxWorld wPruned wMid)
    (hauxMO : SameAuxWorld wMid wOrig)
    (hndNames : (fns.map (·.name)).Nodup)
    (hndParams : ∀ f ∈ fns, (f.params.map Prod.fst).Nodup)
    (hPlain : ∀ f ∈ fns, isPlainExpr f.body = true)
    (hPrunedHas : WorldHasFns wPruned (lowerCodecPrimOps cfg fns))
    (hMidHas : WorldHasFns wMid (lowerCodecPrimOpsCore cfg fns))
    (hMidProv : WorldProvidesFns wMid (lowerCodecPrimOpsCore cfg fns))
    (hOrigHas : WorldHasFns wOrig fns)
    (hOrigProv : WorldProvidesFns wOrig fns)
    (hExtPM : ∀ nm args res,
      (∀ f ∈ lowerCodecPrimOps cfg fns, qualified f.name ≠ nm) →
      wPruned.prepare nm args = .ok res → wMid.prepare nm args = .ok res)
    (hExtMO : ∀ nm args res,
      (∀ f' ∈ lowerCodecPrimOpsCore cfg fns, qualified f'.name ≠ nm) →
      wMid.prepare nm args = .ok res → wOrig.prepare nm args = .ok res)
    (hspec : CodecPrimIntrinsicWorld wOrig (activeCodecPrimBindings cfg))
    {nm : String} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn wPruned nm args h r h') :
    EvalFn wOrig nm args h r h' := by
  have evMid : EvalFn wMid nm args h r h' := by
    unfold lowerCodecPrimOps at hPrunedHas hExtPM
    cases hroots : cfg.pruneRoots with
    | none =>
      rw [hroots] at hPrunedHas hExtPM
      have hsub : WorldSub wPruned wMid := by
        refine ⟨hauxPM, fun nm' args' res hprep => ?_⟩
        by_cases hex : ∃ f ∈ lowerCodecPrimOpsCore cfg fns, qualified f.name = nm'
        · obtain ⟨f, hf, rfl⟩ := hex
          rcases res with ⟨types, locals, body⟩
          obtain ⟨rfl, hlen, rfl, rfl⟩ := hPrunedHas f hf args' types locals body hprep
          exact hMidProv f hf args' hlen
        · exact hExtPM nm' args' res (fun f hf heq => hex ⟨f, hf, heq⟩) hprep
      exact evalFn_of_worldSub hsub ev
    | some roots =>
      rw [hroots] at hPrunedHas hExtPM
      exact pruneUnreachable_backward hauxPM hPrunedHas hMidProv hExtPM ev
  exact lowerCodecPrimOpsCore_backward hNoEnums hauxMO hndNames hndParams hPlain
    hMidHas hOrigHas hOrigProv hExtMO hspec evMid

end WholeProgramBackward

/-! ## Section 6: `CodecPrimLowerBridge`, 3-Field Corollaries & End-to-End `Claim.Accepted` / `CodecPrimCert` -/

section EndToEndCodecPrim

open IxCC.Lam.Erase.Proof (CheckedProgram)
open IxCC.AiurBackend.CompiledCert (ArtifactKind)
open IxCC.AiurBackend.TypedWorld (checkTypedWorld)
open IxCC.AiurBackend.TypedBackward (natCoreProgram)
open IxCC.AiurBackend.TypedClaim (typed_entry_source_sound_checked result_fieldNat)
open IxCC.AiurBackend.Claim (Accepted obs_nat)
open IxCC.AiurBackend.Progress (checkShape neverStuck_of_checkShape)

/-- Bundles the structural world correspondence connecting a final pruned `IxCodec`-linked
world `wPruned` back through its unpruned intermediate world `wMid` to the pre-intrinsic
`TypedLower` world `wOrig`. -/
structure CodecPrimLowerBridge {F : Type} [Field F] [DecidableEq F]
    (wPruned : World F) (cfg : CodecPrimConfig) (fns : List Fn) (wOrig : World F) where
  wMid : World F
  noEnums : cfg.enums = []
  auxPM : SameAuxWorld wPruned wMid
  auxMO : SameAuxWorld wMid wOrig
  ndNames : (fns.map (·.name)).Nodup
  ndParams : ∀ f ∈ fns, (f.params.map Prod.fst).Nodup
  plain : ∀ f ∈ fns, isPlainExpr f.body = true
  prunedHas : WorldHasFns wPruned (lowerCodecPrimOps cfg fns)
  midHas : WorldHasFns wMid (lowerCodecPrimOpsCore cfg fns)
  midProv : WorldProvidesFns wMid (lowerCodecPrimOpsCore cfg fns)
  origHas : WorldHasFns wOrig fns
  origProv : WorldProvidesFns wOrig fns
  extPM : ∀ nm args res,
    (∀ f ∈ lowerCodecPrimOps cfg fns, qualified f.name ≠ nm) →
    wPruned.prepare nm args = .ok res → wMid.prepare nm args = .ok res
  extMO : ∀ nm args res,
    (∀ f' ∈ lowerCodecPrimOpsCore cfg fns, qualified f'.name ≠ nm) →
    wMid.prepare nm args = .ok res → wOrig.prepare nm args = .ok res
  intrinsicWorld : CodecPrimIntrinsicWorld wOrig (activeCodecPrimBindings cfg)

/-- Lift any `EvalFn` derivation across a `CodecPrimLowerBridge`. -/
theorem CodecPrimLowerBridge.backward {F : Type} [Field F] [DecidableEq F]
    {wPruned wOrig : World F} {cfg : CodecPrimConfig} {fns : List Fn}
    (bridge : CodecPrimLowerBridge wPruned cfg fns wOrig)
    {nm : String} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn wPruned nm args h r h') :
    EvalFn wOrig nm args h r h' :=
  lowerCodecPrimOps_backward bridge.noEnums bridge.auxPM bridge.auxMO bridge.ndNames
    bridge.ndParams bridge.plain bridge.prunedHas bridge.midHas bridge.midProv
    bridge.origHas bridge.origProv bridge.extPM bridge.extMO bridge.intrinsicWorld ev

/-- Goldilocks (`p_G`) specialization of `lowerCodecPrimOps_backward`. -/
theorem lowerCodecPrimOps_backward_goldilocks
    {wPruned wOrig : World GLF} {cfg : CodecPrimConfig} {fns : List Fn}
    (bridge : CodecPrimLowerBridge wPruned cfg fns wOrig)
    {nm : String} {args : List (SourceValue GLF)} {h h' : Heap GLF} {r : SourceValue GLF}
    (ev : EvalFn wPruned nm args h r h') :
    EvalFn wOrig nm args h r h' :=
  bridge.backward ev

/-- BN254 `Fr` specialization of `lowerCodecPrimOps_backward`. -/
theorem lowerCodecPrimOps_backward_bn254
    {wPruned wOrig : World Aiur.Library.Field.BN254.F} {cfg : CodecPrimConfig} {fns : List Fn}
    (bridge : CodecPrimLowerBridge wPruned cfg fns wOrig)
    {nm : String} {args : List (SourceValue Aiur.Library.Field.BN254.F)}
    {h h' : Heap Aiur.Library.Field.BN254.F} {r : SourceValue Aiur.Library.Field.BN254.F}
    (ev : EvalFn wPruned nm args h r h') :
    EvalFn wOrig nm args h r h' :=
  bridge.backward ev

/-- BLS12-381 `Fr` specialization of `lowerCodecPrimOps_backward`. -/
theorem lowerCodecPrimOps_backward_bls12381
    {wPruned wOrig : World Aiur.Library.Field.BLS12381.F} {cfg : CodecPrimConfig} {fns : List Fn}
    (bridge : CodecPrimLowerBridge wPruned cfg fns wOrig)
    {nm : String} {args : List (SourceValue Aiur.Library.Field.BLS12381.F)}
    {h h' : Heap Aiur.Library.Field.BLS12381.F} {r : SourceValue Aiur.Library.Field.BLS12381.F}
    (ev : EvalFn wPruned nm args h r h') :
    EvalFn wOrig nm args h r h' :=
  bridge.backward ev

/-- **Direct `Claim.Accepted` Soundness Bridge (Goldilocks)**: composes an accepted Goldilocks
`Claim.Accepted` proof on a `lowerCodecPrimOps`-linked circuit directly with
`CodecPrimLowerBridge` + `TypedClaim` + `Progress.checkShape`. -/
theorem accepted_codecPrim_nat {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {shapeCert : Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lp : LoweredProgram} {cpCfg : CodecPrimConfig}
    (hnc : natCoreProgram f.fir shapeCert = true)
    (hlow : TypedLower.lowerProgram f.fir shapeCert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program GLF} (prepared : Aiur.Modules.Prepared moduleProg)
    {sOrig : Aiur.Generic.Source GLF}
    (hwOrig : checkTypedWorld sOrig lp = true)
    (bridge : CodecPrimLowerBridge prepared.environment.source.world cpCfg
      lp.program.functions sOrig.world)
    {i : Nat} {g : Fir.FunId} (hexp : f.fir.exports[i]? = some g)
    {retR : Rep} (hret : lp.exportReps[i]? = some retR) (hfn : retR.isFieldNat = true)
    {as : List GLF} {y : GLF}
    (acc : Accepted prepared i (as.map Value.field) (.field y))
    (hcov : f.Covered c (i, as.map ZMod.val))
    {shapes : SrcShape.Cert} (hshape : checkShape f.src shapes i as.length = true) :
    ∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .ok v ∧
      Sem.Lang.obs (S := CheckedProgram) v = some (.nat y.val) := by
  obtain ⟨id, compiled, physical, dcfg, plan, external, entry, rom, wires, output, root, rows,
    certified, bits, activated, selected, hname, valid, signed, rooted, outside, bound,
    checked, arguments, decoded⟩ := acc
  obtain ⟨value, heap, hevalMod, hrep⟩ :=
    prepared.depth_grouped_activated_heap_sound_goldilocks compiled physical certified bits plan
      activated selected valid signed rooted outside bound checked arguments decoded
  obtain ⟨entry', hsel', hevalFn⟩ := hevalMod
  rw [selected, Option.some.injEq] at hsel'
  subst hsel'
  rw [hname] at hevalFn
  have evOrig : EvalFn sOrig.world (qualified (entryName i))
      (as.map (Value.field : GLF → SourceValue GLF)) [] value heap :=
    bridge.backward hevalFn
  have hnsPred : ∀ ns : List Nat,
      as.map (Value.field : GLF → SourceValue GLF) = ns.map (fun n => .field (n : GLF)) →
      Compose.NeverStuck ⟨f.src, f.checked⟩ (i, ns) := by
    intro ns hargs
    have hlen : ns.length = as.length := by
      have := congrArg List.length hargs; simp only [List.length_map] at this; exact this.symm
    exact neverStuck_of_checkShape (by rw [hlen]; exact hshape)
  obtain ⟨ns, w, hns, hargs, hrepGet, htvr, hsrc⟩ :=
    typed_entry_source_sound_checked hf hnc hlow fieldCompatible64_goldilocks hwOrig hexp evOrig hnsPred
  have hretEq : TypedRep.repOf f.fir shapeCert (TypedRep.scanFeatures f.fir) (shapeCert.fn g).ret = retR := by
    rw [hrepGet, Option.some.injEq] at hret; exact hret
  rw [hretEq] at htvr
  have hvals : as.map ZMod.val = ns := vals_of_fields_zmod natLimit_le_goldilocks hns hargs
  rw [hvals] at hcov ⊢
  obtain ⟨n, hn, rfl, hy⟩ := result_fieldNat hfn htvr hrep
  have hny : y.val = n := by rw [← hy]; exact val_natCast_lt_zmod natLimit_le_goldilocks hn
  obtain ⟨k, v, hrun, hobs⟩ := hsrc hcov
  exact ⟨k, v, hrun, by rw [hny]; exact Eq.trans hobs (obs_nat n)⟩

/-- End-to-end compilation certificate for `IxCodec`-linked circuits over any prime field `F`. -/
structure CodecPrimCert {F : Type} [Field F] [DecidableEq F]
    {P : Fir.Program} {shapeCert : Fir.Shape.ShapeCert}
    {sched : Schedule.CircuitSchedule} {lp : LoweredProgram}
    {cpCfg : CodecPrimConfig} {lpLinked : LoweredProgram}
    {moduleProg : Aiur.Modules.Program F}
    (prepared : Aiur.Modules.Prepared moduleProg) (entryIdx : Nat) where
  lowered : TypedLower.lowerProgram P shapeCert sched = .ok lp
  natCoreOk : natCoreProgram P shapeCert = true
  linkedEq : lpLinked = lowerCodecPrimProgram cpCfg lp
  aliasSpec : AliasSpec
  targetEntryEq : aliasSpec.targetEntry = qualified (entryName entryIdx)
  identityOk : aliasSpec.hasWrapper = false →
    aliasSpec.entry = aliasSpec.targetEntry ∧ aliasSpec.assertOk = false
  worldOk : checkCodecPrimLinkedWorld prepared.environment.source lpLinked (some aliasSpec) = true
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
  entryNameEq : entry.resolved.name = aliasSpec.entry
  artifactKind : ArtifactKind
  artifactBytes : ByteArray
  artifactDigest : Ixon.Address
  digestEq : artifactDigest = Ixon.Address.blake3Pure artifactBytes

/-- **End-to-End Multi-Field `--assert-ok` Theorem for `CodecPrimCert`** over any prime field
`ZMod p` (`[Fact (Nat.Prime p)]`). -/
theorem CodecPrimCert.accepted_assertOk_source {p : Nat} [Fact (Nat.Prime p)]
    (fc : FieldCompatible64 (ZMod p))
    (characteristic : ∀ n : Nat, 0 < n → n ≤ 2 ^ 39 * 2 ^ 24 → (n : ZMod p) ≠ 0)
    (hnat : natLimit ≤ p)
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {shapeCert : Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lp : LoweredProgram} {cpCfg : CodecPrimConfig} {lpLinked : LoweredProgram}
    {moduleProg : Aiur.Modules.Program (ZMod p)} {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat} {g : Fir.FunId}
    (cert : CodecPrimCert (P := f.fir) (shapeCert := shapeCert) (sched := sched) (lp := lp)
      (cpCfg := cpCfg) (lpLinked := lpLinked) prepared i)
    (hAssert : cert.aliasSpec.assertOk = true)
    (hexp : f.fir.exports[i]? = some g)
    {retR : Rep} (hret : lp.exportReps[i]? = some retR) (hfn : retR.isFieldNat = true)
    {sOrig : Aiur.Generic.Source (ZMod p)}
    (hwOrig : checkTypedWorld sOrig lp = true)
    (bridge : CodecPrimLowerBridge prepared.environment.source.world cpCfg
      lp.program.functions sOrig.world)
    {as : List (ZMod p)}
    {rom : Aiur.WidthROM (ZMod p)} (valid : rom.Valid)
    {wires : List (Aiur.WireValue (ZMod p))} {output : Aiur.WireValue (ZMod p)}
    (signed : Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message (ZMod p)}
    (rooted : Aiur.Optimized.Depth.erase cert.dcfg root =
      Aiur.Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow (ZMod p))} (bound : rows.length ≤ 2 ^ 39)
    (checked : cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues cert.compiled.specialized.program.enums wires
      (Aiur.entryValues (as.map Value.field)))
    (decoded : output.decode cert.compiled.specialized.program.enums = some (.tuple []))
    (hcov : f.Covered c (i, as.map ZMod.val))
    {shapes : SrcShape.Cert} (hshape : checkShape f.src shapes i as.length = true) :
    ∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .ok v ∧
      Sem.Lang.obs (S := CheckedProgram) v = some (.nat 1) := by
  obtain ⟨certified, bits, activated⟩ :=
    Aiur.Optimized.Physical.Prepared.checkDepthPlan_sound cert.depthPlanOk
  obtain ⟨value, heap, hevalMod, _⟩ :=
    prepared.depth_grouped_activated_heap_sound cert.compiled cert.physical certified bits
      cert.plan activated cert.selected valid signed rooted outside bound characteristic
      checked arguments decoded
  obtain ⟨entry', hsel', hevEntry⟩ := hevalMod
  rw [cert.selected, Option.some.injEq] at hsel'
  subst hsel'
  rw [cert.entryNameEq] at hevEntry
  have hCompChk : checkCompressionWorld prepared.environment.source lpLinked (some cert.aliasSpec) = true :=
    (checkCodecPrimLinkedWorld_sound cert.worldOk).1
  have hAliasChk : checkAliasEntry prepared.environment.source cert.aliasSpec = true :=
    (checkCompressionWorld_sound hCompChk).1 cert.aliasSpec rfl
  have hTarget : EvalFn prepared.environment.source.world (qualified (entryName i))
      (as.map (Value.field : ZMod p → SourceValue (ZMod p))) [] (.field 1) heap := by
    cases hWrap : cert.aliasSpec.hasWrapper with
    | true =>
      have hS := aliasEntry_sound_of_check hWrap hAliasChk hevEntry
      simp only [hAssert, ↓reduceIte, cert.targetEntryEq] at hS
      exact hS.2
    | false =>
      have hAF := (cert.identityOk hWrap).2
      rw [hAssert] at hAF; cases hAF
  have evOrig : EvalFn sOrig.world (qualified (entryName i))
      (as.map (Value.field : ZMod p → SourceValue (ZMod p))) [] (.field 1) heap :=
    bridge.backward hTarget
  have hnsPred : ∀ ns : List Nat,
      as.map (Value.field : ZMod p → SourceValue (ZMod p)) =
        ns.map (fun n => .field (n : ZMod p)) →
      Compose.NeverStuck ⟨f.src, f.checked⟩ (i, ns) := by
    intro ns hargs
    have hlen : ns.length = as.length := by
      have := congrArg List.length hargs; simp only [List.length_map] at this; exact this.symm
    exact neverStuck_of_checkShape (by rw [hlen]; exact hshape)
  obtain ⟨ns, w, hns, hargs, hrepGet, htvr, hsrc⟩ :=
    typed_entry_source_sound_checked hf cert.natCoreOk cert.lowered fc hwOrig hexp evOrig hnsPred
  have hretEq : TypedRep.repOf f.fir shapeCert (TypedRep.scanFeatures f.fir) (shapeCert.fn g).ret = retR := by
    rw [hrepGet, Option.some.injEq] at hret; exact hret
  rw [hretEq] at htvr
  have hvals : as.map ZMod.val = ns := vals_of_fields_zmod hnat hns hargs
  rw [hvals] at hcov ⊢
  obtain ⟨n, _, hn, rfl, hveq⟩ := htvr.fieldNat_inv hfn
  have hcast : (n : ZMod p) = (1 : ZMod p) := Value.field.inj hveq.symm
  have hn1 : n = 1 := by
    have hv := congrArg ZMod.val hcast
    rw [val_natCast_lt_zmod hnat hn, ZMod.val_one] at hv
    exact hv
  subst hn1
  obtain ⟨k, v, hrun, hobs⟩ := hsrc hcov
  exact ⟨k, v, hrun, Eq.trans hobs (obs_nat 1)⟩

/-- Goldilocks (`p_G`) concrete end-to-end `CodecPrimCert` theorem. -/
theorem codecPrimCert_assertOk_goldilocks
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {shapeCert : Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lp : LoweredProgram} {cpCfg : CodecPrimConfig} {lpLinked : LoweredProgram}
    {moduleProg : Aiur.Modules.Program GLF} {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat} {g : Fir.FunId}
    (cert : CodecPrimCert (P := f.fir) (shapeCert := shapeCert) (sched := sched) (lp := lp)
      (cpCfg := cpCfg) (lpLinked := lpLinked) prepared i)
    (hAssert : cert.aliasSpec.assertOk = true)
    (hexp : f.fir.exports[i]? = some g)
    {retR : Rep} (hret : lp.exportReps[i]? = some retR) (hfn : retR.isFieldNat = true)
    {sOrig : Aiur.Generic.Source GLF} (hwOrig : checkTypedWorld sOrig lp = true)
    (bridge : CodecPrimLowerBridge prepared.environment.source.world cpCfg
      lp.program.functions sOrig.world)
    {as : List GLF}
    {rom : Aiur.WidthROM GLF} (valid : rom.Valid)
    {wires : List (Aiur.WireValue GLF)} {output : Aiur.WireValue GLF}
    (signed : Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message GLF}
    (rooted : Aiur.Optimized.Depth.erase cert.dcfg root =
      Aiur.Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow GLF)} (bound : rows.length ≤ 2 ^ 39)
    (checked : cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues cert.compiled.specialized.program.enums wires
      (Aiur.entryValues (as.map Value.field)))
    (decoded : output.decode cert.compiled.specialized.program.enums = some (.tuple []))
    (hcov : f.Covered c (i, as.map ZMod.val))
    {shapes : SrcShape.Cert} (hshape : checkShape f.src shapes i as.length = true) :
    ∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .ok v ∧
      Sem.Lang.obs (S := CheckedProgram) v = some (.nat 1) :=
  cert.accepted_assertOk_source fieldCompatible64_goldilocks depth_characteristic_goldilocks
    natLimit_le_goldilocks hf hAssert hexp hret hfn hwOrig bridge valid signed rooted outside
    bound checked arguments decoded hcov hshape

/-- BN254 `Fr` concrete end-to-end `CodecPrimCert` theorem. -/
theorem codecPrimCert_assertOk_bn254
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {shapeCert : Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lp : LoweredProgram} {cpCfg : CodecPrimConfig} {lpLinked : LoweredProgram}
    {moduleProg : Aiur.Modules.Program Aiur.Library.Field.BN254.F}
    {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat} {g : Fir.FunId}
    (cert : CodecPrimCert (P := f.fir) (shapeCert := shapeCert) (sched := sched) (lp := lp)
      (cpCfg := cpCfg) (lpLinked := lpLinked) prepared i)
    (hAssert : cert.aliasSpec.assertOk = true)
    (hexp : f.fir.exports[i]? = some g)
    {retR : Rep} (hret : lp.exportReps[i]? = some retR) (hfn : retR.isFieldNat = true)
    {sOrig : Aiur.Generic.Source Aiur.Library.Field.BN254.F}
    (hwOrig : checkTypedWorld sOrig lp = true)
    (bridge : CodecPrimLowerBridge prepared.environment.source.world cpCfg
      lp.program.functions sOrig.world)
    {as : List Aiur.Library.Field.BN254.F}
    {rom : Aiur.WidthROM Aiur.Library.Field.BN254.F} (valid : rom.Valid)
    {wires : List (Aiur.WireValue Aiur.Library.Field.BN254.F)}
    {output : Aiur.WireValue Aiur.Library.Field.BN254.F}
    (signed : Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message Aiur.Library.Field.BN254.F}
    (rooted : Aiur.Optimized.Depth.erase cert.dcfg root =
      Aiur.Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow Aiur.Library.Field.BN254.F)} (bound : rows.length ≤ 2 ^ 39)
    (checked : cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues cert.compiled.specialized.program.enums wires
      (Aiur.entryValues (as.map Value.field)))
    (decoded : output.decode cert.compiled.specialized.program.enums = some (.tuple []))
    (hcov : f.Covered c (i, as.map ZMod.val))
    {shapes : SrcShape.Cert} (hshape : checkShape f.src shapes i as.length = true) :
    ∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .ok v ∧
      Sem.Lang.obs (S := CheckedProgram) v = some (.nat 1) :=
  cert.accepted_assertOk_source fieldCompatible64_bn254 depth_characteristic_bn254
    natLimit_le_bn254 hf hAssert hexp hret hfn hwOrig bridge valid signed rooted outside
    bound checked arguments decoded hcov hshape

/-- BLS12-381 `Fr` concrete end-to-end `CodecPrimCert` theorem. -/
theorem codecPrimCert_assertOk_bls12381
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {shapeCert : Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lp : LoweredProgram} {cpCfg : CodecPrimConfig} {lpLinked : LoweredProgram}
    {moduleProg : Aiur.Modules.Program Aiur.Library.Field.BLS12381.F}
    {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat} {g : Fir.FunId}
    (cert : CodecPrimCert (P := f.fir) (shapeCert := shapeCert) (sched := sched) (lp := lp)
      (cpCfg := cpCfg) (lpLinked := lpLinked) prepared i)
    (hAssert : cert.aliasSpec.assertOk = true)
    (hexp : f.fir.exports[i]? = some g)
    {retR : Rep} (hret : lp.exportReps[i]? = some retR) (hfn : retR.isFieldNat = true)
    {sOrig : Aiur.Generic.Source Aiur.Library.Field.BLS12381.F}
    (hwOrig : checkTypedWorld sOrig lp = true)
    (bridge : CodecPrimLowerBridge prepared.environment.source.world cpCfg
      lp.program.functions sOrig.world)
    {as : List Aiur.Library.Field.BLS12381.F}
    {rom : Aiur.WidthROM Aiur.Library.Field.BLS12381.F} (valid : rom.Valid)
    {wires : List (Aiur.WireValue Aiur.Library.Field.BLS12381.F)}
    {output : Aiur.WireValue Aiur.Library.Field.BLS12381.F}
    (signed : Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message Aiur.Library.Field.BLS12381.F}
    (rooted : Aiur.Optimized.Depth.erase cert.dcfg root =
      Aiur.Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow Aiur.Library.Field.BLS12381.F)} (bound : rows.length ≤ 2 ^ 39)
    (checked : cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues cert.compiled.specialized.program.enums wires
      (Aiur.entryValues (as.map Value.field)))
    (decoded : output.decode cert.compiled.specialized.program.enums = some (.tuple []))
    (hcov : f.Covered c (i, as.map ZMod.val))
    {shapes : SrcShape.Cert} (hshape : checkShape f.src shapes i as.length = true) :
    ∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .ok v ∧
      Sem.Lang.obs (S := CheckedProgram) v = some (.nat 1) :=
  cert.accepted_assertOk_source fieldCompatible64_bls12381 depth_characteristic_bls12381
    natLimit_le_bls12381 hf hAssert hexp hret hfn hwOrig bridge valid signed rooted outside
    bound checked arguments decoded hcov hshape

end EndToEndCodecPrim

/-! ## Section 7: Dual-Mode Goldilocks Smoke Check & Kernel-Checked Axiom Fences -/

/-- Goldilocks elaboration smoke check verifying BOTH:
1. Direct zero-copy `Bytes::Stream` canonical lowering (`inlineOps := true`), AND
2. Pre-elim `DataByteList` (`Prog::D0`) + strictly monomorphic structs (`BoolE`, `DigestW`,
   `ParseTag4S`, `ParseAddrS`, `ParseBytesS`, `SkipResS`) with `splitTagToU32 := true`
   and demand-synthesized `_codec_D0_to_stream` / `_codec_stream_to_D0` adapters,
while verifying `Rep.obj` (`Lower.objTy`) is rejected fail-closed! -/
def smokeCheckCodecPrimLink (_ : Unit) : String :=
  -- Fail-closed check: Rep.obj (`Lower.objTy`) must be rejected by `codecPrimOpBody`
  let objRejected :=
    (codecPrimOpBody .readTag0 [("s", Lower.objTy)] Lower.objTy []).isNone &&
    (codecPrimOpBody .writeTag0 [("v", Lower.objTy), ("t", byteStreamTy)] byteStreamTy []).isNone
  if !objRejected then "fail: obj not rejected"
  else
    -- Mode 1: Direct zero-copy Bytes::Stream canonical lowering
    let fnsZeroCopy : List Fn :=
      [ { name := "f_w0", params := [("v", .field), ("t", byteStreamTy)], result := byteStreamTy,
          isInline := false, body := vE "t" }
      , { name := "f_r0", params := [("s", byteStreamTy)],
          result := .tuple [.field, .field, .field, byteStreamTy],
          isInline := false, body := .tuple [litE 0, litE 0, litE 0, vE "s"] }
      , { name := "entry_zc", params := [("v", .field)], result := .field, isInline := false,
          body :=
            letE "nilS" (.store (.construct "Lists::Node" (some [u8Ty]) "Nil" [])) <|
            letE "s1" (callE "f_w0" [vE "v", vE "nilS"]) <|
            .letValue (.tuple [.bind "ok", .bind "lo", .wildcard, .wildcard])
              (callE "f_r0" [vE "s1"]) <|
            .binary .add (vE "ok") (vE "lo") } ]
    let cfgZC : CodecPrimConfig :=
      { bindings := [{ fnName := "f_w0", op := .writeTag0, canInline := true },
                     { fnName := "f_r0", op := .readTag0, canInline := true }]
        inlineOps := true }
    let loweredZC := lowerCodecPrimOps cfgZC fnsZeroCopy
    if !usesCodecPrimLibrary loweredZC then "fail: usesCodecPrimLibrary ZC"
    else
      -- Mode 2: Pre-elim DataByteList + monomorphic structs + splitTagToU32
      let enumsMono : List Aiur.Generic.EnumDecl :=
        [ { name := "BoolE", constructors := [{ name := "C0", fields := [] }, { name := "C1", fields := [] }] }
        , { name := "D0", constructors :=
              [{ name := "Nil", fields := [] },
               { name := "Cons", fields := [.field, .ptr (.named "D0" [])] }] }
        , { name := "DigestW", constructors := [{ name := "Mk", fields := List.replicate 8 .field }] }
        , { name := "ParseTag4S", constructors :=
              [{ name := "Mk", fields := [.named "BoolE" [], .field, .field, .field, .named "D0" []] }] }
        , { name := "ParseAddrS", constructors :=
              [{ name := "Mk", fields := [.named "BoolE" [], .named "DigestW" [], .named "D0" []] }] }
        , { name := "ParseBytesS", constructors :=
              [{ name := "Mk", fields := [.named "BoolE" [], .named "D0" [], .named "D0" []] }] }
        , { name := "SkipResS", constructors :=
              [{ name := "Mk", fields := [.named "BoolE" [], .named "D0" []] }] } ]
      let fnsMono : List Fn :=
        [ { name := "m_w4", params := [("fl", .field), ("v", .field), ("t", .named "D0" [])],
            result := .named "D0" [], isInline := false, body := vE "t" }
        , { name := "m_r4", params := [("s", .named "D0" [])],
            result := .named "ParseTag4S" [], isInline := false,
            body := .construct "ParseTag4S" (some []) "Mk"
              [.construct "BoolE" (some []) "C0" [], litE 0, litE 0, litE 0, vE "s"] }
        , { name := "m_ra", params := [("s", .named "D0" [])],
            result := .named "ParseAddrS" [], isInline := false,
            body := .construct "ParseAddrS" (some []) "Mk"
              [.construct "BoolE" (some []) "C0" [],
               .construct "DigestW" (some []) "Mk" (List.replicate 8 (litE 0)), vE "s"] }
        , { name := "m_rs", params := [("n", .field), ("s", .named "D0" [])],
            result := .named "ParseBytesS" [], isInline := false,
            body := .construct "ParseBytesS" (some []) "Mk"
              [.construct "BoolE" (some []) "C0" [], vE "s", vE "s"] }
        , { name := "m_sk", params := [("n", .field), ("s", .named "D0" [])],
            result := .named "SkipResS" [], isInline := false,
            body := .construct "SkipResS" (some []) "Mk"
              [.construct "BoolE" (some []) "C0" [], vE "s"] }
        , { name := "entry_mono", params := [("fl", .field), ("v", .field)],
            result := .field, isInline := false,
            body :=
              letE "d0" (.construct "D0" (some []) "Nil" []) <|
              letE "d1" (callE "m_w4" [vE "fl", vE "v", vE "d0"]) <|
              matchE (callE "m_r4" [vE "d1"])
                [(.construct (.named "ParseTag4S" []) "Mk"
                    [.wildcard, .bind "f", .bind "lo", .wildcard, .bind "r1"],
                  matchE (callE "m_ra" [vE "r1"])
                    [(.construct (.named "ParseAddrS" []) "Mk"
                        [.wildcard, .wildcard, .wildcard],
                      .binary .add (vE "f") (vE "lo"))])] } ]
      let cfgMono : CodecPrimConfig :=
        { bindings :=
            [ { fnName := "m_w4", op := .writeTag4, canInline := false }
            , { fnName := "m_r4", op := .readTag4, canInline := false }
            , { fnName := "m_ra", op := .readAddr32, canInline := false }
            , { fnName := "m_rs", op := .readBytesSlice, canInline := false }
            , { fnName := "m_sk", op := .skipBytesN, canInline := false } ]
          enums := enumsMono
          splitTagToU32 := true }
      let loweredMono := lowerCodecPrimOps cfgMono fnsMono
      let adaptedInlineOk :=
        ["m_w4", "m_r4", "m_ra", "m_rs", "m_sk"].all fun nm =>
          match loweredMono.find? (·.name == nm) with
          | some f => f.isInline
          | none => false
      if !adaptedInlineOk then "fail: adapted wrapper not isInline"
      else
        let progMod : Aiur.Modules.Program Nat :=
          { modules := [{
              name := moduleName
              body := .definitions { program := {
                enums := enumsMono
                functions := loweredZC ++ loweredMono
              }}
            }] }
        let fullProg : Aiur.Modules.Program GLF :=
          ((((Aiur.Library.U8.templates.append Aiur.Library.List.declarations).append
              Aiur.Library.Bytes.declarations).append codecPrimModule).append progMod).toField _
        match Aiur.Modules.prepare fullProg ["Prog::entry_zc", "Prog::entry_mono"] with
        | .error e => s!"prepare_error: {e}"
        | .ok prep =>
          let s := prep.environment.source
          let d : MonoByteListDesc := ⟨"D0", "Nil", "Cons"⟩
          let adapters := [codecDataByteListToStreamFn d, codecStreamToDataByteListFn d]
          let names := adapters.map fun f => qualified f.name
          let changedFns := s.program.functions.map fun f =>
            if names.contains f.name then { f with body := .tuple [] } else f
          let changed := { s with program := { s.program with functions := changedFns } }
          if !(checkCodecPrimBaseFns s && checkCodecPrimFunctions s) then "fail: codecPrim checks"
          else if adapters.all fun f => checkPreparedFunction s enumsMono f &&
              !checkPreparedFunction s enumsMono { f with body := .tuple [] } &&
              !checkPreparedFunction changed enumsMono f then "ok"
          else "fail: codec adapter bodies"

#guard smokeCheckCodecPrimLink () == "ok"

section AxiomFences

/-- info: 'IxCC.AiurBackend.CodecPrimLink.eval_codecDataByteListToStream_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eval_codecDataByteListToStream_sound

/-- info: 'IxCC.AiurBackend.CodecPrimLink.eval_codecStreamToDataByteList_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eval_codecStreamToDataByteList_sound

/-- info: 'IxCC.AiurBackend.CodecPrimLink.lowerCodecPrimOps_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerCodecPrimOps_plain

/-- info: 'IxCC.AiurBackend.CodecPrimLink.evalFn_codecPrimOp_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalFn_codecPrimOp_sound

/-- info: 'IxCC.AiurBackend.CodecPrimLink.lowerCodecPrimOps_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerCodecPrimOps_backward

/-- info: 'IxCC.AiurBackend.CodecPrimLink.accepted_codecPrim_nat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms accepted_codecPrim_nat

/-- info: 'IxCC.AiurBackend.CodecPrimLink.codecPrimCert_assertOk_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms codecPrimCert_assertOk_goldilocks

/-- info: 'IxCC.AiurBackend.CodecPrimLink.codecPrimCert_assertOk_bn254' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms codecPrimCert_assertOk_bn254

/-- info: 'IxCC.AiurBackend.CodecPrimLink.codecPrimCert_assertOk_bls12381' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms codecPrimCert_assertOk_bls12381

end AxiomFences

end IxCC.AiurBackend.CodecPrimLink


