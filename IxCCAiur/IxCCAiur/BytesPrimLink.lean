import IxCCAiur.BytesPrimSpec
import IxCCAiur.CompressionIntrinsics
import IxCCAiur.CompressionIntrinsicsProof
import IxCCAiur.InlineFuseProof
import IxCCAiur.TypedClaim

set_option linter.unusedTactic false

/-! # Certified Dynamic Linking for Bulk Bytes, Address & Fixed-Width BLAKE3 Chips (`IxCCAiur.BytesPrimLink`)

Provides certified `@[circuit_intrinsic "ixvm.bytes.*"]` and `@[circuit_intrinsic "blake3.hash_*"]`
lowering, monomorphic `TypedRep` adapter synthesis (STRICTLY never touching `Prog::Obj` / `Rep.obj`!),
demand-driven multi-field linking, and end-to-end backward soundness bridging `IxCCAiur`-compiled
programs to the verified chips in `IxCCAiur.BytesPrimSpec` — with zero TCB expansion:

1. **Verified Bytes / Address / Fixed-Width BLAKE3 Taxonomy (`BytesPrimOp`, 16 ops)**:
   - Address & digest equality: `"ixvm.bytes.addr_eq"`, `"ixvm.bytes.digest_words_eq"`,
     `"ixvm.bytes.bytes_eq_8"`.
   - Bit / crumb decomposition: `"ixvm.bytes.byte_crumbs4"`.
   - Canonical address / digest / stream conversions: `"ixvm.bytes.digest_to_addr"`,
     `"ixvm.bytes.addr_to_digest"`, `"ixvm.bytes.digest_to_stream"`,
     `"ixvm.bytes.prepend_digest"`, `"ixvm.bytes.addr_to_stream"`.
   - 64-bit little-endian codec: `"ixvm.bytes.u64_to_le"`, `"ixvm.bytes.u64_from_le"`,
     `"ixvm.bytes.u64_to_stream"`, `"ixvm.bytes.u64_from_stream"`.
   - Fixed-width 1/2-block BLAKE3: `"blake3.hash_leaf33"`, `"blake3.hash_node65"`,
     `"blake3.hash_proj"`.
2. **Monomorphic `TypedRep` Adapter Synthesis (Zero `Rep.obj`)**:
   - Canonical direct ABI (`Bytes::AddressRef`, `[Field; 8]`, `Bytes::Stream`, `UInt64::U64`,
     `Field`, `(Field, Field, Field, Field)`).
   - Monomorphic lowered struct/enum adapters (`DigestWordsDesc` 1-ctor 8-`Field` enum,
     `BoolEnumDesc` 2-ctor 0-field enum, `QuadFieldDesc` 1-ctor 4-`Field` enum, and
     `CompressionIntrinsics.DataByteListSpec` `Prog::D<id>` byte lists when pre-zero-copy).
   - Fail-closed rejection of `Prog::Obj` / `Rep.obj` (`isObjTy`) and polymorphic signatures.
3. **Plainness Preservation (`Lower.isPlainExpr = true`) & Demand-Driven Linking**:
   - `bytesPrimOpExpr_plain`, `bytesPrimOpBody_plain`, `lowerBytesPrimExpr_plain`,
     `lowerBytesPrimFn_plain`, `lowerBytesPrimOpsCore_plain`, `lowerBytesPrimOps_plain`.
   - `usesBytesPrimLibrary`, `linkedProgramWithBytesPrimNat`, `linkedProgramWithBytesPrim`,
     `checkBytesPrimLinkedWorld`, `checkBytesPrimLinkedWorld_sound`.
4. **Certified Per-Op & Whole-Program Backward Soundness**:
   - `BytesPrimOpSpec` & `evalFn_bytesPrimOp_sound` discharging all 14 ops directly from
     `BytesPrimSpec.BytesPrimContracts`.
   - `BytesPrimIntrinsicWorld`, `lowerBytesPrimOpsCore_backward`, `lowerBytesPrimOps_backward`,
     and concrete 3-field corollaries (Goldilocks, BN254 `Fr`, BLS12-381 `Fr`).
5. **Compile-Time Goldilocks Smoke Check & Axiom Fences**:
   - `#guard smokeCheckBytesPrimLink == "ok"` verifying end-to-end lowering + linking +
     `Aiur.Modules.prepare` + `checkBytesPrimWorld` + `World.checkFunctions`.
   - `#guard_msgs #print axioms` pinning `[propext, Classical.choice, Quot.sound]`.

Strictly pure Lean 4, total (zero `partial`), zero `sorry`, zero `admit`, zero `axiom`,
zero `native_decide`, zero `bv_decide`. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.BytesPrimLink

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.AiurBackend.Lower
  (Expr Pat Fn natLimit moduleName qualified qualifyName qualifyPat qualifyExpr
   qualifyPatF qualifyExprF hasDoubleColon allDistinct allDistinct_iff_nodup
   isPlainExpr isPlainList isPlainArms isPlainExpr_qualifyExprF
   vE litE letE matchE callE addE funName entryName)
open IxCC.AiurBackend.Gadgets
  (FieldCompatible goldilocks_fieldCompatible WorldHasFn
   evalFn_plain_inv evalExpr_var_inv evalExpr_call_inv)
open IxCC.AiurBackend.TypedGadgets (fieldCompatible64_goldilocks)
open IxCC.AiurBackend.TypedRep (Rep)
open IxCC.AiurBackend.TypedLower (LoweredProgram)
open IxCC.AiurBackend.InlineFuse (pruneUnreachable)
open IxCC.AiurBackend.InlineFuseProof
  (SameAuxWorld WorldHasFns WorldProvidesFns WorldSub
   evalFn_of_worldSub pruneUnreachable_backward world_transformBodies_backward
   map_qualifyExprF map_qualifyArmsF)
open IxCC.AiurBackend.Blake3Spec (bv u64v checkBlake3Functions)
open IxCC.AiurBackend.WitnessIO (u8Ty byteStreamTy ByteStreamRel checkIxvmIOFunctions)
open IxCC.AiurBackend.CompressionIntrinsics
  (AliasSpec LinkConfig
   usesGoldilocksLibrary usesBlake3Library usesStarkIOLibrary usesKzgIOLibrary
   usesIxvmIOLibrary checkCompressionWorld)
open IxCC.AiurBackend.CompressionIntrinsicsProof
  (GLF natLimit_le_goldilocks val_natCast_lt_zmod vals_of_fields_zmod)
open IxCC.AiurBackend.BytesPrimSpec
  (u64Ty addressRefTy digestWordsTy AddressRefRel digestWordsVal addrToWords u64ToLeBytes
   packBytesLE bytesPrimModule checkU8BitDecompTable checkBytesPrimFunctions
   checkBytesPrimWorld BytesPrimContracts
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

/-! ## Section 3: Plainness Preservation Theorems (`Lower.isPlainExpr = true`) -/

private theorem isPlainList_map_vE : ∀ (xs : List String), isPlainList (xs.map vE) = true
  | [] => rfl
  | x :: rest => by
    change (isPlainExpr (vE x) && isPlainList (rest.map vE)) = true
    rw [isPlainList_map_vE rest]; rfl

private theorem isPlainList_paramVars :
    ∀ (ps : List (String × Lower.Ty)), isPlainList (ps.map fun p => vE p.1) = true
  | [] => rfl
  | p :: rest => by
    change (isPlainExpr (vE p.1) && isPlainList (rest.map fun p => vE p.1)) = true
    rw [isPlainList_paramVars rest]; rfl

private theorem isPlainList_indexVars (nm : String) :
    ∀ (ks : List Nat), isPlainList (ks.map fun i => Expr.index (vE nm) i) = true
  | [] => rfl
  | k :: rest => by
    change (isPlainExpr (Expr.index (vE nm) k) && isPlainList (rest.map fun i => Expr.index (vE nm) i)) = true
    rw [isPlainList_indexVars nm rest]; rfl

private theorem isPlainExpr_unpackDigestWordsExpr (dw : DigestWordsDesc) (pfx : String)
    {e : Expr} {k : Expr → Expr} (he : isPlainExpr e = true)
    (hk : ∀ x, isPlainExpr x = true → isPlainExpr (k x) = true) :
    isPlainExpr (unpackDigestWordsExpr dw pfx e k) = true := by
  unfold unpackDigestWordsExpr
  have hscr : isPlainExpr (if dw.boxed then Expr.load e else e) = true := by
    cases dw.boxed <;> simp [isPlainExpr, he]
  have harr : isPlainExpr (.array (((List.range 8).map fun i => s!"_bp_{pfx}_{i}").map vE)) = true := by
    simp only [isPlainExpr]
    exact isPlainList_map_vE _
  dsimp only [matchE]
  simp only [isPlainExpr, isPlainArms, hscr, hk _ harr, Bool.and_true]

private theorem isPlainExpr_packDigestWordsExpr (dw : DigestWordsDesc) {e : Expr}
    (he : isPlainExpr e = true) :
    isPlainExpr (packDigestWordsExpr dw e) = true := by
  unfold packDigestWordsExpr
  cases dw.boxed with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, letE, isPlainExpr, he, Bool.true_and, isPlainList_indexVars]
  | true => simp only [↓reduceIte, letE, isPlainExpr, he, Bool.true_and, isPlainList_indexVars]

private theorem isPlainExpr_packDigestWordsVarExpr (dw : DigestWordsDesc) (varNm : String) :
    isPlainExpr (packDigestWordsVarExpr dw varNm) = true := by
  unfold packDigestWordsVarExpr
  cases dw.boxed <;> simp only [Bool.false_eq_true, ↓reduceIte, isPlainExpr, isPlainList_indexVars]

private theorem isPlainExpr_packAddr64Expr (ad : Addr64Desc) {e : Expr}
    (he : isPlainExpr e = true) :
    isPlainExpr (packAddr64Expr ad e) = true := by
  unfold packAddr64Expr
  have hlo : isPlainExpr (packDigestWordsVarExpr ad.loDesc "_bp_a64_lo") = true :=
    isPlainExpr_packDigestWordsVarExpr _ _
  have hhi : isPlainExpr (packDigestWordsVarExpr ad.hiDesc "_bp_a64_hi") = true :=
    isPlainExpr_packDigestWordsVarExpr _ _
  cases ad.boxed <;> simp [isPlainExpr, isPlainList, he, hlo, hhi]

private theorem isPlainExpr_wrapBoolResult? {enums : List Aiur.Generic.EnumDecl}
    {resTy : Lower.Ty} {e out : Expr} (he : isPlainExpr e = true)
    (hw : wrapBoolResult? enums resTy e = some out) :
    isPlainExpr out = true := by
  unfold wrapBoolResult? at hw
  split at hw
  · injection hw with hw; subst hw; exact he
  · cases hbd : findBoolEnumDesc enums resTy with
    | none => rw [hbd] at hw; cases hw
    | some bd =>
      rw [hbd] at hw; injection hw with hw; subst hw
      simp [matchE, isPlainExpr, isPlainArms, isPlainList, he]

private theorem isPlainExpr_wrapQuadResult? {enums : List Aiur.Generic.EnumDecl}
    {resTy : Lower.Ty} {e out : Expr} (he : isPlainExpr e = true)
    (hw : wrapQuadResult? enums resTy e = some out) :
    isPlainExpr out = true := by
  unfold wrapQuadResult? at hw
  split at hw
  · injection hw with hw; subst hw; exact he
  · cases hqd : findQuadFieldDesc enums resTy with
    | none => rw [hqd] at hw; cases hw
    | some qd =>
      rw [hqd] at hw; injection hw with hw; subst hw
      cases qd.boxed <;> simp [isPlainExpr, isPlainList, vE, he]

/-- `bytesPrimOpExpr` always produces a plain expression when inputs are plain. -/
theorem bytesPrimOpExpr_plain {op : BytesPrimOp} {xs : List Expr} {e : Expr}
    (he : bytesPrimOpExpr op xs = some e) (hxs : isPlainList xs = true) :
    isPlainExpr e = true := by
  unfold bytesPrimOpExpr at he
  split at he
  · injection he with he; subst he; simp [callE, isPlainExpr, hxs]
  · cases he

/-- `bytesPrimOpBody` always produces a strictly plain expression (`Lower.isPlainExpr = true`). -/
theorem bytesPrimOpBody_plain {op : BytesPrimOp} {params : List (String × Lower.Ty)}
    {resTy : Lower.Ty} {enums : List Aiur.Generic.EnumDecl}
    {useIxvmStreamAdapters : Bool} {body : Expr}
    (h : bytesPrimOpBody op params resTy enums useIxvmStreamAdapters = some body) :
    isPlainExpr body = true := by
  unfold bytesPrimOpBody at h
  split at h
  · cases h
  · split at h
    · injection h with h; subst h
      simp only [callE, isPlainExpr]
      exact isPlainList_paramVars _
    · split at h
      · split at h
        · exact isPlainExpr_wrapBoolResult? (by simp [callE, isPlainExpr, isPlainList, vE]) h
        · split at h
          · exact isPlainExpr_wrapBoolResult? (by simp [callE, isPlainExpr, isPlainList, vE]) h
          · split at h
            · split at h
              · exact isPlainExpr_wrapBoolResult?
                  (isPlainExpr_unpackDigestWordsExpr _ _ (by simp [isPlainExpr, vE]) fun _ ha =>
                    isPlainExpr_unpackDigestWordsExpr _ _ (by simp [isPlainExpr, vE]) fun _ hb => by
                      simp [callE, isPlainExpr, isPlainList, ha, hb]) h
              · cases h
            · cases h
      · split at h
        · exact isPlainExpr_wrapBoolResult? (by simp [callE, isPlainExpr, isPlainList, vE]) h
        · split at h
          · split at h
            · exact isPlainExpr_wrapBoolResult?
                (isPlainExpr_unpackDigestWordsExpr _ _ (by simp [isPlainExpr, vE]) fun _ ha =>
                  isPlainExpr_unpackDigestWordsExpr _ _ (by simp [isPlainExpr, vE]) fun _ hb => by
                    simp [callE, isPlainExpr, isPlainList, ha, hb]) h
            · cases h
          · cases h
      · split at h
        · exact isPlainExpr_wrapQuadResult? (by simp [callE, isPlainExpr, isPlainList, vE]) h
        · split at h
          · rcases Option.map_eq_some_iff.mp h with ⟨out, hout, rfl⟩
            have hp := isPlainExpr_wrapQuadResult? (by simp [callE, isPlainExpr, isPlainList, vE]) hout
            simp [isPlainExpr, vE, hp]
          · cases h
      · split at h
        · split at h
          · injection h with h; subst h
            exact isPlainExpr_unpackDigestWordsExpr _ _ (by simp [isPlainExpr, vE]) fun _ he => by
              simp [callE, isPlainExpr, isPlainList, he]
          · cases h
        · cases h
      · split at h
        · split at h
          · injection h with h; subst h
            exact isPlainExpr_packDigestWordsExpr _ (by simp [callE, isPlainExpr, isPlainList, vE])
          · cases h
        · cases h
      · split at h
        · split at h
          · injection h with h; subst h
            exact isPlainExpr_unpackDigestWordsExpr _ _ (by simp [isPlainExpr, vE]) fun _ he => by
              simp [callE, isPlainExpr, isPlainList, he]
          · cases h
        · split at h
          · split at h
            · injection h with h; subst h
              simp only [callE, isPlainExpr, isPlainList, Bool.and_true]
              exact isPlainExpr_unpackDigestWordsExpr _ _ (by simp [isPlainExpr, vE]) fun _ he => by
                simp [isPlainExpr, isPlainList, he]
            · cases h
          · cases h
      · split at h
        · split at h
          · injection h with h; subst h
            exact isPlainExpr_unpackDigestWordsExpr _ _ (by simp [isPlainExpr, vE]) fun _ he => by
              simp [callE, isPlainExpr, isPlainList, vE, he]
          · cases h
        · split at h
          · split at h
            · dsimp only at h
              generalize hsIn : (if _ == byteStreamTy then some (vE _)
                else Option.map (fun dIn => callE (WitnessIO.dataByteListToStreamName dIn) [vE _])
                  (CompressionIntrinsics.findDataByteListDesc enums _)) = sInE? at h
              generalize hwOut : (if resTy == byteStreamTy then some id
                else Option.map (fun dOut e => callE (WitnessIO.streamToDataByteListName dOut) [e])
                  (CompressionIntrinsics.findDataByteListDesc enums resTy)) = wrapOut? at h
              have hsPlain : ∀ sInE, sInE? = some sInE → isPlainExpr sInE = true := by
                intro sInE hs
                rw [← hsIn] at hs
                split at hs
                · injection hs with hs; subst hs; rfl
                · rcases Option.map_eq_some_iff.mp hs with ⟨_, _, rfl⟩
                  simp [callE, isPlainExpr, isPlainList, vE]
              have hwPlain : ∀ wrapOut, wrapOut? = some wrapOut →
                  ∀ e, isPlainExpr e = true → isPlainExpr (wrapOut e) = true := by
                intro wrapOut hw e he
                rw [← hwOut] at hw
                split at hw
                · injection hw with hw; subst hw; exact he
                · rcases Option.map_eq_some_iff.mp hw with ⟨_, _, rfl⟩
                  simp [callE, isPlainExpr, isPlainList, he]
              cases sInE? with
              | none => cases h
              | some sInE =>
                cases wrapOut? with
                | none => cases h
                | some wrapOut =>
                  injection h with h; subst h
                  refine hwPlain wrapOut rfl _ ?_
                  exact isPlainExpr_unpackDigestWordsExpr _ _ (by simp [isPlainExpr, vE]) fun _ he => by
                    simp [callE, isPlainExpr, isPlainList, he, hsPlain sInE rfl]
            · cases h
          · cases h
      · split at h
        · exact isPlainExpr_wrapBoolResult? (by simp [callE, isPlainExpr, isPlainList, vE]) h
        · cases h
      · split at h
        · injection h with h; subst h; simp [callE, isPlainExpr, isPlainList, vE]
        · cases h
      · split at h
        · injection h with h; subst h; simp [callE, isPlainExpr, isPlainList, vE]
        · cases h
      · split at h
        · injection h with h; subst h
          exact isPlainExpr_unpackDigestWordsExpr _ _ (by simp [isPlainExpr, vE]) fun _ he =>
            isPlainExpr_packDigestWordsExpr _ (by simp [callE, isPlainExpr, isPlainList, he])
        · cases h
      · split at h
        · injection h with h; subst h
          exact isPlainExpr_unpackDigestWordsExpr _ _ (by simp [isPlainExpr, vE]) fun _ hl =>
            isPlainExpr_unpackDigestWordsExpr _ _ (by simp [isPlainExpr, vE]) fun _ hr =>
              isPlainExpr_packDigestWordsExpr _ (by simp [callE, isPlainExpr, isPlainList, hl, hr])
        · cases h
      · split at h
        · injection h with h; subst h
          exact isPlainExpr_unpackDigestWordsExpr _ _ (by simp [isPlainExpr, vE]) fun _ hb =>
            isPlainExpr_packDigestWordsExpr _ (by simp [callE, isPlainExpr, isPlainList, vE, hb])
        · cases h
      · split at h
        · injection h with h; subst h
          exact isPlainExpr_unpackDigestWordsExpr _ _ (by simp [isPlainExpr, vE]) fun _ ehl =>
            isPlainExpr_unpackDigestWordsExpr _ _ (by simp [isPlainExpr, vE]) fun _ ehh =>
              isPlainExpr_unpackDigestWordsExpr _ _ (by simp [isPlainExpr, vE]) fun _ em0 =>
                isPlainExpr_unpackDigestWordsExpr _ _ (by simp [isPlainExpr, vE]) fun _ em1 =>
                  isPlainExpr_unpackDigestWordsExpr _ _ (by simp [isPlainExpr, vE]) fun _ em2 =>
                    isPlainExpr_unpackDigestWordsExpr _ _ (by simp [isPlainExpr, vE]) fun _ em3 =>
                      isPlainExpr_packAddr64Expr _
                        (by simp [callE, isPlainExpr, isPlainList, vE, ehl, ehh, em0, em1, em2, em3])
        · cases h
      · exact isPlainExpr_wrapQuadResult? (by simp [callE, isPlainExpr, isPlainList, vE]) h
      · cases h

theorem lowerBytesPrimCall_plain (bindings : List BytesPrimBinding) (inlineOps : Bool)
    (nm : String) (targs : Option (List Lower.Ty)) {xs' : List Expr}
    (hxs : isPlainList xs' = true) :
    isPlainExpr (lowerBytesPrimCall bindings inlineOps nm targs xs') = true := by
  unfold lowerBytesPrimCall
  split
  · cases bindings.find? (·.fnName == nm) with
    | none => simp [isPlainExpr, hxs]
    | some b =>
      dsimp only
      split
      · cases he : bytesPrimOpExpr b.op xs' with
        | none => simp [Option.getD, isPlainExpr, hxs]
        | some e => exact bytesPrimOpExpr_plain he hxs
      · simp [isPlainExpr, hxs]
  · simp [isPlainExpr, hxs]

mutual

theorem lowerBytesPrimExpr_plain (bindings : List BytesPrimBinding) (inlineOps : Bool) :
    ∀ (e : Expr), isPlainExpr e = true →
      isPlainExpr (lowerBytesPrimExpr bindings inlineOps e) = true
  | .call nm targs xs, h =>
    lowerBytesPrimCall_plain bindings inlineOps nm targs
      (lowerBytesPrimExprList_plain bindings inlineOps xs h)
  | .tuple xs, h | .array xs, h | .construct _ _ _ xs, h | .constructAs _ _ _ xs, h
  | .record _ xs, h | .update _ xs, h | .builtin _ xs, h =>
    lowerBytesPrimExprList_plain bindings inlineOps xs h
  | .repeat x _, h | .index x _, h | .slice x _ _, h | .member x _, h
  | .project x _, h | .store x, h | .load x, h | .hint _ x _, h | .neg x, h =>
    lowerBytesPrimExpr_plain bindings inlineOps x h
  | .binary _ x y, h | .letValue _ x y, h => by
    simp only [isPlainExpr, Bool.and_eq_true] at h
    simp only [lowerBytesPrimExpr, isPlainExpr,
      lowerBytesPrimExpr_plain bindings inlineOps x h.1,
      lowerBytesPrimExpr_plain bindings inlineOps y h.2, Bool.and_self]
  | .matchValue s arms, h => by
    simp only [isPlainExpr, Bool.and_eq_true] at h
    simp only [lowerBytesPrimExpr, isPlainExpr,
      lowerBytesPrimExpr_plain bindings inlineOps s h.1,
      lowerBytesPrimArms_plain bindings inlineOps arms h.2, Bool.and_self]
  | .literal _, _ | .var _, _ => rfl
  | .global _ _, h | .control _ _, h => by simp [isPlainExpr] at h

theorem lowerBytesPrimExprList_plain (bindings : List BytesPrimBinding) (inlineOps : Bool) :
    ∀ (xs : List Expr), isPlainList xs = true →
      isPlainList (lowerBytesPrimExprList bindings inlineOps xs) = true
  | [], _ => rfl
  | x :: xs, h => by
    simp only [isPlainList, Bool.and_eq_true] at h
    simp only [lowerBytesPrimExprList, isPlainList,
      lowerBytesPrimExpr_plain bindings inlineOps x h.1,
      lowerBytesPrimExprList_plain bindings inlineOps xs h.2, Bool.and_self]

theorem lowerBytesPrimArms_plain (bindings : List BytesPrimBinding) (inlineOps : Bool) :
    ∀ (arms : List (Pat × Expr)), isPlainArms arms = true →
      isPlainArms (lowerBytesPrimArms bindings inlineOps arms) = true
  | [], _ => rfl
  | (_, b) :: rest, h => by
    simp only [isPlainArms, Bool.and_eq_true] at h
    simp only [lowerBytesPrimArms, isPlainArms,
      lowerBytesPrimExpr_plain bindings inlineOps b h.1,
      lowerBytesPrimArms_plain bindings inlineOps rest h.2, Bool.and_self]

end

private theorem adaptersForBytesPrimFn_plain (enums : List Aiur.Generic.EnumDecl)
    (useIxvmStreamAdapters : Bool) (b : BytesPrimBinding) (f : Fn) :
    ∀ g ∈ adaptersForBytesPrimFn enums useIxvmStreamAdapters b f, isPlainExpr g.body = true := by
  intro g hg
  unfold adaptersForBytesPrimFn at hg
  split at hg
  · cases hg
  · generalize b.op = op at hg
    generalize f.params = ps at hg
    cases op <;> simp only at hg
    case digestToStream =>
      rcases ps with _ | ⟨⟨_, dTy⟩, _ | _⟩
      · cases hg
      · cases h1 : (f.result == byteStreamTy)
        · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hg
          cases h2 : (findDigestWordsDesc enums dTy).isSome
          · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hg; cases hg
          · simp only [h2, ↓reduceIte] at hg
            cases hdl : CompressionIntrinsics.findDataByteListDesc enums f.result with
            | none => simp only [hdl] at hg; cases hg
            | some dOut =>
              simp only [hdl, List.mem_singleton] at hg
              subst hg; exact WitnessIO.isPlainExpr_streamToDataByteListBody dOut
        · simp only [h1, ↓reduceIte] at hg; cases hg
      · cases hg
    case prependDigest =>
      rcases ps with _ | ⟨⟨_, dTy⟩, _ | ⟨⟨_, tTy⟩, _ | _⟩⟩
      · cases hg
      · cases hg
      · cases h1 : (tTy == byteStreamTy && f.result == byteStreamTy)
        · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hg
          cases h2 : (findDigestWordsDesc enums dTy).isSome
          · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hg; cases hg
          · simp only [h2, ↓reduceIte] at hg
            rcases List.mem_append.mp hg with hIn | hOut
            · cases h3 : (tTy == byteStreamTy)
              · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hIn
                cases hdl : CompressionIntrinsics.findDataByteListDesc enums tTy with
                | none => simp only [hdl] at hIn; cases hIn
                | some dIn =>
                  simp only [hdl, List.mem_singleton] at hIn
                  subst hIn; exact WitnessIO.isPlainExpr_dataByteListToStreamBody dIn
              · simp only [h3, ↓reduceIte] at hIn; cases hIn
            · cases h4 : (f.result == byteStreamTy)
              · simp only [h4, Bool.false_eq_true, ↓reduceIte] at hOut
                cases hdl : CompressionIntrinsics.findDataByteListDesc enums f.result with
                | none => simp only [hdl] at hOut; cases hOut
                | some dOut =>
                  simp only [hdl, List.mem_singleton] at hOut
                  subst hOut; exact WitnessIO.isPlainExpr_streamToDataByteListBody dOut
              · simp only [h4, ↓reduceIte] at hOut; cases hOut
        · simp only [h1, ↓reduceIte] at hg; cases hg
      · cases hg
    all_goals cases hg

theorem lowerBytesPrimFn_plain (bindings : List BytesPrimBinding) (inlineOps : Bool)
    {f : Fn} (enums : List Aiur.Generic.EnumDecl := [])
    (useIxvmStreamAdapters : Bool := false)
    (hf : isPlainExpr f.body = true) :
    isPlainExpr (lowerBytesPrimFn bindings inlineOps f enums useIxvmStreamAdapters).body = true := by
  unfold lowerBytesPrimFn
  cases bindings.find? (·.fnName == f.name) with
  | none => exact lowerBytesPrimExpr_plain bindings inlineOps f.body hf
  | some b =>
    dsimp only
    split
    · cases hbody : bytesPrimOpBody b.op f.params f.result enums useIxvmStreamAdapters with
      | none => exact lowerBytesPrimExpr_plain bindings inlineOps f.body hf
      | some body' => exact bytesPrimOpBody_plain hbody
    · exact lowerBytesPrimExpr_plain bindings inlineOps f.body hf

theorem lowerBytesPrimOpsCore_plain (cfg : BytesPrimConfig) {fns : List Fn}
    (hfns : ∀ f ∈ fns, isPlainExpr f.body = true) :
    ∀ f ∈ lowerBytesPrimOpsCore cfg fns, isPlainExpr f.body = true := by
  intro f hf
  unfold lowerBytesPrimOpsCore at hf
  dsimp only at hf
  split at hf
  · exact hfns f hf
  · split at hf
    · rcases List.mem_append.mp hf with hmap | hadapt
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hmap
        exact lowerBytesPrimFn_plain _ _ _ _ (hfns g hg)
      · unfold demandedBytesPrimAdapters at hadapt
        split at hadapt
        · cases hadapt
        · have hraw := mem_dedupBytesFnsByName hadapt
          obtain ⟨g, _, hmem⟩ := List.mem_flatMap.mp hraw
          cases hfind : (activeBytesPrimBindings cfg).find? (·.fnName == g.name) with
          | none => simp [hfind] at hmem
          | some b =>
            simp only [hfind] at hmem
            exact adaptersForBytesPrimFn_plain cfg.enums true b g f hmem
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
      exact lowerBytesPrimFn_plain _ _ _ _ (hfns g hg)

theorem lowerBytesPrimOps_plain (cfg : BytesPrimConfig) {fns : List Fn}
    (hfns : ∀ f ∈ fns, isPlainExpr f.body = true) :
    ∀ f ∈ lowerBytesPrimOps cfg fns, isPlainExpr f.body = true := by
  have hcore := lowerBytesPrimOpsCore_plain cfg hfns
  unfold lowerBytesPrimOps
  cases cfg.pruneRoots with
  | none => exact hcore
  | some roots =>
    intro f hf
    unfold pruneUnreachable at hf
    exact hcore f (List.mem_filter.mp hf).1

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

theorem checkBytesPrimLinkedWorld_sound {F : Type} [Field F] [DecidableEq F]
    (fc : FieldCompatible F) {s : Aiur.Generic.Source F} {lp : LoweredProgram}
    {aliasSpec? : Option AliasSpec}
    (h : checkBytesPrimLinkedWorld s lp aliasSpec? = true) :
    checkCompressionWorld s lp aliasSpec? = true ∧
    (usesBytesPrimLibrary lp.program.functions = true → BytesPrimContracts s.world) := by
  unfold checkBytesPrimLinkedWorld at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  refine ⟨h.1, fun hu => ?_⟩
  rcases h.2 with h0 | h1
  · rw [hu] at h0; cases h0
  · exact BytesPrimContracts.ofCheck fc h1

/-! ## Section 5: Certified Per-Op & Whole-Program Backward Soundness -/

section BackwardSoundness

variable {F : Type} [Field F] [DecidableEq F]

/-- Unified per-op mathematical / heap postcondition satisfied by every `EvalFn` derivation of
`op.qualifiedCall` in any world satisfying `BytesPrimContracts world`. -/
def BytesPrimOpSpec (op : BytesPrimOp) (args : List (SourceValue F))
    (h h' : Heap F) (r : SourceValue F) : Prop :=
  match op, args with
  | .addrEq, [pa, pb] =>
    ∀ a b : Aiur.Library.Bytes.Address,
      AddressRefRel h a pa → AddressRefRel h b pb →
      r = .field (if a = b then 1 else 0) ∧ h' = h
  | .digestWordsEq, [va, vb] =>
    ∀ as bs : Vector F 8,
      va = .tuple (as.toList.map .field) → vb = .tuple (bs.toList.map .field) →
      r = .field (if as = bs then 1 else 0) ∧ h' = h
  | .byteCrumbs4, [v] =>
    h' = h ∧ ∃ n : Nat, n < 256 ∧ v = .field (n : F) ∧
      r = .tuple
        [ .field ((n % 4 : Nat) : F), .field (((n / 4) % 4 : Nat) : F)
        , .field (((n / 16) % 4 : Nat) : F), .field (((n / 64) % 4 : Nat) : F) ]
  | .digestToAddr, [v] =>
    ∀ v0 v1 v2 v3 v4 v5 v6 v7,
      v = .tuple [v0, v1, v2, v3, v4, v5, v6, v7] →
      Heap.Extends h h' ∧
      ∃ ws : Vector UInt32 8,
        v = digestWordsVal ws ∧ AddressRefRel h' (Blake3.Pure.cvBytes ws) r
  | .addrToDigest, [pa] =>
    ∀ addr : Aiur.Library.Bytes.Address,
      AddressRefRel h addr pa → r = digestWordsVal (addrToWords addr) ∧ h' = h
  | .digestToStream, [v] =>
    ∀ v0 v1 v2 v3 v4 v5 v6 v7,
      v = .tuple [v0, v1, v2, v3, v4, v5, v6, v7] →
      Heap.Extends h h' ∧
      ∃ ws : Vector UInt32 8,
        v = digestWordsVal ws ∧ ByteStreamRel h' (Blake3.Pure.cvBytes ws).toList r
  | .prependDigest, [v, tail] =>
    ∀ (v0 v1 v2 v3 v4 v5 v6 v7) (tailBs : List UInt8),
      v = .tuple [v0, v1, v2, v3, v4, v5, v6, v7] → ByteStreamRel h tailBs tail →
      Heap.Extends h h' ∧
      ∃ ws : Vector UInt32 8,
        v = digestWordsVal ws ∧ ByteStreamRel h' ((Blake3.Pure.cvBytes ws).toList ++ tailBs) r
  | .addrToStream, [pa] =>
    ∀ addr : Aiur.Library.Bytes.Address,
      AddressRefRel h addr pa → Heap.Extends h h' ∧ ByteStreamRel h' addr.toList r
  | .bytesEq8, [pa, pb] =>
    ∀ as bs : List UInt8,
      ByteStreamRel h as pa → ByteStreamRel h bs pb →
      r = .field (if as = bs then 1 else 0) ∧ h' = h
  | .u64ToLe, [v] =>
    h' = h ∧ ∃ n : Nat, n < natLimit ∧ v = .field (n : F) ∧ r = u64v (UInt64.ofNat n)
  | .u64FromLe, [vu] =>
    ∀ u : UInt64, vu = u64v u → h' = h ∧ u.toNat < natLimit ∧ r = .field (u.toNat : F)
  | .u64ToStream, [vx, tail] =>
    ∀ tailBs : List UInt8, ByteStreamRel h tailBs tail →
      Heap.Extends h h' ∧
      ∃ n : Nat, n < natLimit ∧ vx = .field (n : F) ∧
        ByteStreamRel h' (u64ToLeBytes (UInt64.ofNat n) ++ tailBs) r
  | .u64FromStream, [s] =>
    ∀ bs : List UInt8, ByteStreamRel h bs s →
      h' = h ∧
      match bs with
      | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: restBs =>
        if b7 = 0 then
          ∃ restPtr,
            r = .tuple [.field 1, .field ((packBytesLE [b0, b1, b2, b3, b4, b5, b6] : Nat) : F), restPtr] ∧
            ByteStreamRel h restBs restPtr
        else r = .tuple [.field 0, .field 0, s]
      | _ => r = .tuple [.field 0, .field 0, s]
  | .blake3HashLeaf33, [v] =>
    ∀ v0 v1 v2 v3 v4 v5 v6 v7,
      v = .tuple [v0, v1, v2, v3, v4, v5, v6, v7] →
      h' = h ∧ ∃ ws : Vector UInt32 8,
        v = digestWordsVal ws ∧
        let bs := (0 : UInt8) :: (Blake3.Pure.cvBytes ws).toList
        r = .tuple ((Aiur.Library.Blake3.packDigest F (Aiur.Library.Blake3.hashModel bs)).toList.map .field) ∧
        Blake3.Pure.cvBytes (Aiur.Library.Blake3.hashModel bs) = Blake3.Pure.digest bs
  | .blake3HashNode65, [vl, vr] =>
    ∀ l0 l1 l2 l3 l4 l5 l6 l7 r0 r1 r2 r3 r4 r5 r6 r7,
      vl = .tuple [l0, l1, l2, l3, l4, l5, l6, l7] →
      vr = .tuple [r0, r1, r2, r3, r4, r5, r6, r7] →
      h' = h ∧ ∃ wsL wsR : Vector UInt32 8,
        vl = digestWordsVal wsL ∧ vr = digestWordsVal wsR ∧
        let bs := (1 : UInt8) :: ((Blake3.Pure.cvBytes wsL).toList ++ (Blake3.Pure.cvBytes wsR).toList)
        r = .tuple ((Aiur.Library.Blake3.packDigest F (Aiur.Library.Blake3.hashModel bs)).toList.map .field) ∧
        Blake3.Pure.cvBytes (Aiur.Library.Blake3.hashModel bs) = Blake3.Pure.digest bs
  | .blake3HashProj, [vtb, vib, vhc, vcb, vb] =>
    ∀ v0 v1 v2 v3 v4 v5 v6 v7,
      vb = .tuple [v0, v1, v2, v3, v4, v5, v6, v7] →
      h' = h ∧ ∃ (tb ib cb : UInt8) (hasCidx : Bool) (ws : Vector UInt32 8),
        vtb = bv tb ∧ vib = bv ib ∧ vcb = bv cb ∧
        vhc = .field (if hasCidx then 1 else 0) ∧
        vb = digestWordsVal ws ∧
        let bs := if hasCidx
          then tb :: ib :: cb :: ((Blake3.Pure.cvBytes ws).toList ++ [0, 0, 0, 0])
          else tb :: ib :: ((Blake3.Pure.cvBytes ws).toList ++ [0, 0, 0, 0])
        r = .tuple ((Aiur.Library.Blake3.packDigest F (Aiur.Library.Blake3.hashModel bs)).toList.map .field) ∧
        Blake3.Pure.cvBytes (Aiur.Library.Blake3.hashModel bs) = Blake3.Pure.digest bs
  | .b2m16Compress64, [vhl, vhh, vm0, vm1, vm2, vm3, vtLo, vtHi, .field isLastF] =>
    ∀ hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hh0 hh1 hh2 hh3 hh4 hh5 hh6 hh7
      a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7
      c0 c1 c2 c3 c4 c5 c6 c7 d0 d1 d2 d3 d4 d5 d6 d7,
      vhl = .tuple [hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7] →
      vhh = .tuple [hh0, hh1, hh2, hh3, hh4, hh5, hh6, hh7] →
      vm0 = .tuple [a0, a1, a2, a3, a4, a5, a6, a7] →
      vm1 = .tuple [b0, b1, b2, b3, b4, b5, b6, b7] →
      vm2 = .tuple [c0, c1, c2, c3, c4, c5, c6, c7] →
      vm3 = .tuple [d0, d1, d2, d3, d4, d5, d6, d7] →
      h' = h ∧ ∃ (hLo hHi m0 m1 m2 m3 : Vector UInt32 8) (tLoN tHiN : Nat),
        tLoN < natLimit ∧ tHiN < natLimit ∧
        vhl = digestWordsVal hLo ∧ vhh = digestWordsVal hHi ∧
        vm0 = digestWordsVal m0 ∧ vm1 = digestWordsVal m1 ∧
        vm2 = digestWordsVal m2 ∧ vm3 = digestWordsVal m3 ∧
        vtLo = .field (tLoN : F) ∧ vtHi = .field (tHiN : F) ∧
        let out := Cryptix.CertiBlake2b.compress
          (words8ToDigest64 hLo hHi) (words32ToBlock128 m0 m1 m2 m3)
          (UInt64.ofNat tLoN) (UInt64.ofNat tHiN) (decide (isLastF ≠ 0))
        r = .tuple [digestWordsVal (digest64LoWords out), digestWordsVal (digest64HiWords out)]
  | .pack16Mod, [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15] =>
    h' = h ∧
    ∃ (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : UInt8),
      v0 = bv b0 ∧ v1 = bv b1 ∧ v2 = bv b2 ∧ v3 = bv b3 ∧
      v4 = bv b4 ∧ v5 = bv b5 ∧ v6 = bv b6 ∧ v7 = bv b7 ∧
      v8 = bv b8 ∧ v9 = bv b9 ∧ v10 = bv b10 ∧ v11 = bv b11 ∧
      v12 = bv b12 ∧ v13 = bv b13 ∧ v14 = bv b14 ∧ v15 = bv b15 ∧
      r = .tuple
        [ .field ((b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)) : Nat) : F)
        , .field ((b4.toNat + 256 * (b5.toNat + 256 * (b6.toNat + 256 * b7.toNat)) : Nat) : F)
        , .field ((b8.toNat + 256 * (b9.toNat + 256 * (b10.toNat + 256 * b11.toNat)) : Nat) : F)
        , .field ((b12.toNat + 256 * (b13.toNat + 256 * (b14.toNat + 256 * b15.toNat)) : Nat) : F) ]
  | _, _ => True

/-- Dispatch theorem discharging `BytesPrimOpSpec` for all 16 `BytesPrimOp`s directly from
`BytesPrimSpec.BytesPrimContracts`. -/
theorem evalFn_bytesPrimOp_sound {world : World F}
    (hc : BytesPrimContracts world) {op : BytesPrimOp}
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn world op.qualifiedCall args h r h') :
    BytesPrimOpSpec op args h h' r := by
  cases op with
  | addrEq =>
    rcases args with _ | ⟨pa, _ | ⟨pb, _ | _⟩⟩
    · trivial
    · trivial
    · intro a b ha hb; exact hc.addr_eq ha hb ev
    · trivial
  | digestWordsEq =>
    rcases args with _ | ⟨va, _ | ⟨vb, _ | _⟩⟩
    · trivial
    · trivial
    · intro as bs h1 h2; subst h1 h2; exact hc.digest_words_eq ev
    · trivial
  | byteCrumbs4 =>
    rcases args with _ | ⟨v, _ | _⟩
    · trivial
    · exact hc.byte_crumbs4 ev
    · trivial
  | digestToAddr =>
    rcases args with _ | ⟨v, _ | _⟩
    · trivial
    · intro v0 v1 v2 v3 v4 v5 v6 v7 hv; subst hv; exact hc.digest_to_addr ev
    · trivial
  | addrToDigest =>
    rcases args with _ | ⟨pa, _ | _⟩
    · trivial
    · intro addr ha; exact hc.addr_to_digest ha ev
    · trivial
  | digestToStream =>
    rcases args with _ | ⟨v, _ | _⟩
    · trivial
    · intro v0 v1 v2 v3 v4 v5 v6 v7 hv; subst hv; exact hc.digest_to_stream ev
    · trivial
  | prependDigest =>
    rcases args with _ | ⟨v, _ | ⟨tail, _ | _⟩⟩
    · trivial
    · trivial
    · intro v0 v1 v2 v3 v4 v5 v6 v7 tailBs hv htl; subst hv; exact hc.prepend_digest htl ev
    · trivial
  | addrToStream =>
    rcases args with _ | ⟨pa, _ | _⟩
    · trivial
    · intro addr ha; exact hc.addr_to_stream ha ev
    · trivial
  | bytesEq8 =>
    rcases args with _ | ⟨pa, _ | ⟨pb, _ | _⟩⟩
    · trivial
    · trivial
    · intro as bs ha hb; exact hc.bytes_eq_8 ha hb ev
    · trivial
  | u64ToLe =>
    rcases args with _ | ⟨v, _ | _⟩
    · trivial
    · exact hc.u64_to_le ev
    · trivial
  | u64FromLe =>
    rcases args with _ | ⟨vu, _ | _⟩
    · trivial
    · intro u hu; subst hu; exact hc.u64_from_le ev
    · trivial
  | u64ToStream =>
    rcases args with _ | ⟨vx, _ | ⟨tail, _ | _⟩⟩
    · trivial
    · trivial
    · intro tailBs htl; exact hc.u64_to_stream htl ev
    · trivial
  | u64FromStream =>
    rcases args with _ | ⟨s, _ | _⟩
    · trivial
    · intro bs hbs; exact hc.u64_from_stream hbs ev
    · trivial
  | blake3HashLeaf33 =>
    rcases args with _ | ⟨v, _ | _⟩
    · trivial
    · intro v0 v1 v2 v3 v4 v5 v6 v7 hv; subst hv; exact hc.blake3_hash_leaf33 ev
    · trivial
  | blake3HashNode65 =>
    rcases args with _ | ⟨vl, _ | ⟨vr, _ | _⟩⟩
    · trivial
    · trivial
    · intro l0 l1 l2 l3 l4 l5 l6 l7 r0 r1 r2 r3 r4 r5 r6 r7 hl hr
      subst hl hr; exact hc.blake3_hash_node65 ev
    · trivial
  | blake3HashProj =>
    rcases args with _ | ⟨vtb, _ | ⟨vib, _ | ⟨vhc, _ | ⟨vcb, _ | ⟨vb, _ | _⟩⟩⟩⟩⟩
    all_goals first | trivial | skip
    intro v0 v1 v2 v3 v4 v5 v6 v7 hvb; subst hvb; exact hc.blake3_hash_proj ev
  | b2m16Compress64 =>
    rcases args with _ | ⟨vhl, _ | ⟨vhh, _ | ⟨vm0, _ | ⟨vm1, _ | ⟨vm2, _ | ⟨vm3, _ | ⟨vtLo, _ | ⟨vtHi, _ | ⟨vil, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals first | trivial | (simp [BytesPrimOpSpec]; done) | skip
    cases vil with
    | field isLastF =>
      intro hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hh0 hh1 hh2 hh3 hh4 hh5 hh6 hh7
        a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7
        c0 c1 c2 c3 c4 c5 c6 c7 d0 d1 d2 d3 d4 d5 d6 d7
        hhl hhh hm0 hm1 hm2 hm3
      subst hhl hhh hm0 hm1 hm2 hm3
      exact hc.b2m16_compress64 ev
    | ptr _ _ | tuple _ | construct _ _ _ => trivial
  | pack16Mod =>
    rcases args with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨v6, _ | ⟨v7, _ | ⟨v8, _ | ⟨v9, _ | ⟨v10, _ | ⟨v11, _ | ⟨v12, _ | ⟨v13, _ | ⟨v14, _ | ⟨v15, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals first | trivial | skip
    exact hc.pack_16bytes_mod ev

/-- Per-binding backward contract linking a `BytesPrim` intrinsic call (and any permitted
stream overload via `BytesPrimOp.allowsAlt`) back to the original pure-Lean `Prog::<fnName>`
function in `wOrig`. -/
structure BytesPrimBindingSpec (wOrig : World F) (b : BytesPrimBinding) : Prop where
  noColon : hasDoubleColon b.fnName.toList = false
  canonical : ∀ args h h' r,
    args.length = b.op.arity →
    EvalFn wOrig b.op.qualifiedCall args h r h' →
    BytesPrimOpSpec b.op args h h' r →
    EvalFn wOrig (qualified b.fnName) args h r h'
  altOp : ∀ (op' : BytesPrimOp) args h h' r,
    b.op.allowsAlt op' = true →
    args.length = op'.arity →
    EvalFn wOrig op'.qualifiedCall args h r h' →
    BytesPrimOpSpec op' args h h' r →
    EvalFn wOrig (qualified b.fnName) args h r h'

/-- World-level contract bundle for `lowerBytesPrimOps` over `wOrig`. -/
structure BytesPrimIntrinsicWorld (wOrig : World F) (bindings : List BytesPrimBinding) : Prop where
  contracts : bindings ≠ [] → BytesPrimContracts wOrig
  bindings_ok : ∀ b ∈ bindings, BytesPrimBindingSpec wOrig b

private theorem qualifyName_eq_of_no_colon {s : String} (hno : hasDoubleColon s.toList = false) :
    qualifyName s = qualified s := by
  simp [qualifyName, hno]

private theorem evalArgs_length {world : World F} {locals : Environment F Nat} :
    ∀ {es : List (Aiur.Generic.Expr F)} {h h' : Heap F} {vals : List (SourceValue F)},
      EvalArgs world [] locals es h vals h' → vals.length = es.length
  | [], _, _, _, .nil => rfl
  | _ :: _, _, _, _, .cons _ tl => by simp [evalArgs_length tl]

theorem evalExpr_bytesPrimOpExpr_inv {world : World F} {locals : Environment F Nat}
    {op : BytesPrimOp} {xs : List Expr} {e : Expr}
    (hop : bytesPrimOpExpr op xs = some e)
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (qualifyExprF F e) h r h') :
    ∃ vs hm,
      EvalArgs world [] locals (xs.map (qualifyExprF F)) h vs hm ∧
      vs.length = op.arity ∧
      EvalFn world op.qualifiedCall vs hm r h' := by
  unfold bytesPrimOpExpr at hop
  split at hop
  · next hlen =>
    injection hop with he; subst he
    simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
      qualifyName_bytesPrimOp, map_qualifyExprF] at ev
    obtain ⟨vs, hm, eva, hcal⟩ := evalExpr_call_inv ev
    have h1 := evalArgs_length eva
    rw [List.length_map] at h1
    exact ⟨vs, hm, eva, h1.trans (beq_iff_eq.mp hlen), hcal⟩
  · cases hop

private theorem find_zip_nodup_mem {α : Type*} {ks : List String} {vs : List α}
    (hnd : ks.Nodup) (hlen : ks.length = vs.length) :
    ∀ {k v}, (k, v) ∈ ks.zip vs → (ks.zip vs).find? (·.1 == k) = some (k, v) := by
  induction ks generalizing vs with
  | nil => intro _ _ h; cases h
  | cons a ks' ih =>
    cases vs with
    | nil => simp at hlen
    | cons b vs' =>
      simp only [List.nodup_cons] at hnd
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      intro k v hmem
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | hrest
      · simp
      · have hne : a ≠ k := by
          intro he; subst he
          exact hnd.1 (List.of_mem_zip hrest).1
        simp only [List.zip_cons_cons, List.find?_cons, beq_eq_false_iff_ne.mpr hne]
        exact ih hnd.2 hlen hrest

private theorem evalArgs_paramVars_inv {world : World F} {locals : Environment F Nat}
    {ps : List String} {args : List (SourceValue F)}
    (hlook : ∀ k v, (k, v) ∈ ps.zip args → locals.find? (·.1 == k) = some (k, v))
    (hlen : ps.length = args.length)
    {vs : List (SourceValue F)} {h h' : Heap F}
    (ev : EvalArgs world [] locals ((ps.map vE).map (qualifyExprF F)) h vs h') :
    vs = args ∧ h' = h := by
  induction ps generalizing args vs h h' with
  | nil =>
    cases args with
    | nil => cases ev; exact ⟨rfl, rfl⟩
    | cons _ _ => simp at hlen
  | cons p ps' ih =>
    cases args with
    | nil => simp at hlen
    | cons a args' =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.map_cons, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
      cases ev with | cons evp evr =>
      obtain ⟨hl, rfl⟩ := evalExpr_var_inv evp
      have hpa := hlook p a (by simp)
      rw [hpa] at hl; injection hl with hp; injection hp with _ ha; subst ha
      obtain ⟨rfl, rfl⟩ := ih (fun k v hm => hlook k v (List.mem_cons_of_mem _ hm)) hlen evr
      exact ⟨rfl, rfl⟩

private theorem evalArgs_lift_backward {wOrig : World F} {locals : Environment F Nat}
    {es es' : List Expr} {vs : List (SourceValue F)} {h h' : Heap F}
    (hf : List.Forall₂ (fun x x' =>
      ∀ h1 h2 r,
        EvalExpr wOrig [] locals (qualifyExprF F x') h1 r h2 →
        EvalExpr wOrig [] locals (qualifyExprF F x) h1 r h2) es es')
    (ha : EvalArgs wOrig [] locals (es'.map (qualifyExprF F)) h vs h') :
    EvalArgs wOrig [] locals (es.map (qualifyExprF F)) h vs h' := by
  induction hf generalizing vs h h' with
  | nil => exact ha
  | cons hhd _ ih =>
    cases ha with | cons ev0 evr =>
    exact .cons (hhd _ _ _ ev0) (ih evr)

private theorem selectArm_lift_backward {wOrig : World F} {h : Heap F} {v : SourceValue F} :
    ∀ {arms arms' : List (Pat × Expr)} {bs : Environment F Nat} {body' : Aiur.Generic.Expr F},
      List.Forall₂ (fun a a' => a.1 = a'.1 ∧
        ∀ bs' h1 h2 r,
          EvalExpr wOrig [] bs' (qualifyExprF F a'.2) h1 r h2 →
          EvalExpr wOrig [] bs' (qualifyExprF F a.2) h1 r h2) arms arms' →
      SourceSemantics.selectArm wOrig [] h v
        (arms'.map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) =
        .ok (some (bs, body')) →
      ∃ body : Aiur.Generic.Expr F,
        SourceSemantics.selectArm wOrig [] h v
          (arms.map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) =
          .ok (some (bs, body)) ∧
        ∀ locals h1 h2 r, EvalExpr wOrig [] locals body' h1 r h2 → EvalExpr wOrig [] locals body h1 r h2
  | [], [], _, _, .nil, hsel => by simp [SourceSemantics.selectArm, pure, Except.pure] at hsel
  | (p, b) :: rest, (p', b') :: rest', bs, body', .cons ⟨hp, hb⟩ htl, hsel => by
    subst hp
    simp only [List.map_cons, SourceSemantics.selectArm, bind, Except.bind] at hsel ⊢
    cases hm : wOrig.matchPattern [] h (qualifyPatF F p) v with
    | error _ => simp [hm] at hsel
    | ok opt =>
      rw [hm] at hsel
      cases opt with
      | some bs0 =>
        simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hsel
        obtain ⟨rfl, rfl⟩ := hsel
        exact ⟨qualifyExprF F b, rfl, fun locals h1 h2 r ev => hb locals h1 h2 r ev⟩
      | none =>
        exact selectArm_lift_backward htl hsel

private theorem evalExpr_lowerBytesPrimCall_backward {wOrig : World F}
    {bindings : List BytesPrimBinding} {inlineOps : Bool}
    (hspec : BytesPrimIntrinsicWorld wOrig bindings)
    {locals : Environment F Nat} {nm : String} {targs : Option (List Lower.Ty)}
    {xs xs' : List Expr}
    (hrel : List.Forall₂ (fun x x' =>
      ∀ h h' r,
        EvalExpr wOrig [] locals (qualifyExprF F x') h r h' →
        EvalExpr wOrig [] locals (qualifyExprF F x) h r h') xs xs')
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr wOrig [] locals
      (qualifyExprF F (lowerBytesPrimCall bindings inlineOps nm targs xs')) h r h') :
    EvalExpr wOrig [] locals (qualifyExprF F (.call nm targs xs)) h r h' := by
  have hfallback :
      EvalExpr wOrig [] locals (qualifyExprF F (.call nm targs xs')) h r h' →
      EvalExpr wOrig [] locals (qualifyExprF F (.call nm targs xs)) h r h' := by
    intro evc
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyExprF] at evc ⊢
    cases evc with
    | call ea ef => exact .call (evalArgs_lift_backward hrel ea) ef
  unfold lowerBytesPrimCall at ev
  by_cases hinl : inlineOps = true
  · simp only [hinl, ↓reduceIte] at ev
    cases hfind : bindings.find? (·.fnName == nm) with
    | none => rw [hfind] at ev; exact hfallback ev
    | some b =>
      rw [hfind] at ev
      dsimp only at ev
      by_cases hcond : (b.canInline && targs == some []) = true
      · simp only [hcond, ↓reduceIte] at ev
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        obtain ⟨_, rfl⟩ := hcond
        have hbMem : b ∈ bindings := List.mem_of_find?_eq_some hfind
        have hneNil : bindings ≠ [] := List.ne_nil_of_mem hbMem
        have hbNm : b.fnName = nm := by
          have := List.find?_some hfind; simpa [beq_iff_eq] using this
        have hbSpec := hspec.bindings_ok b hbMem
        have hqn : qualifyName nm = qualified b.fnName := by
          rw [← hbNm]; exact qualifyName_eq_of_no_colon hbSpec.noColon
        have hInst : instanceName [] (qualified b.fnName) (some []) = qualified b.fnName := by
          simp [instanceName, Instance.symbol]
        cases he : bytesPrimOpExpr b.op xs' with
        | none =>
          rw [he] at ev; simp only [Option.getD] at ev; exact hfallback ev
        | some e' =>
          rw [he] at ev; simp only [Option.getD] at ev
          obtain ⟨vs, hm, eva', hlen, hcal⟩ := evalExpr_bytesPrimOpExpr_inv he ev
          have eva := evalArgs_lift_backward hrel eva'
          have hopSpec := evalFn_bytesPrimOp_sound (hspec.contracts hneNil) hcal
          have hfn := hbSpec.canonical vs hm h' r hlen hcal hopSpec
          simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyExprF, hqn,
            Option.map_some, List.map_nil]
          exact .call eva (by rwa [hInst])
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at ev
        exact hfallback ev
  · simp only [hinl, Bool.false_eq_true, ↓reduceIte] at ev
    exact hfallback ev

mutual

theorem evalExpr_lowerBytesPrimExpr_backward {wOrig : World F}
    {bindings : List BytesPrimBinding} {inlineOps : Bool}
    (hspec : BytesPrimIntrinsicWorld wOrig bindings) :
    ∀ (e : Expr) (locals : Environment F Nat) (h h' : Heap F) (r : SourceValue F),
      EvalExpr wOrig [] locals (qualifyExprF F (lowerBytesPrimExpr bindings inlineOps e)) h r h' →
      EvalExpr wOrig [] locals (qualifyExprF F e) h r h'
  | .call nm targs xs, locals, h, h', r, ev =>
    evalExpr_lowerBytesPrimCall_backward hspec
      (evalExpr_lowerBytesPrimExprList_forall2 hspec xs locals) ev
  | .tuple xs, locals, h, h', r, ev => by
    simp only [lowerBytesPrimExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
      map_qualifyExprF] at ev ⊢
    cases ev with | tuple hargs =>
    exact .tuple (evalArgs_lift_backward (evalExpr_lowerBytesPrimExprList_forall2 hspec xs locals) hargs)
  | .array xs, locals, h, h', r, ev => by
    simp only [lowerBytesPrimExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
      map_qualifyExprF] at ev ⊢
    cases ev with | array hargs =>
    exact .array (evalArgs_lift_backward (evalExpr_lowerBytesPrimExprList_forall2 hspec xs locals) hargs)
  | .construct nm targs ctor xs, locals, h, h', r, ev => by
    simp only [lowerBytesPrimExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
      map_qualifyExprF] at ev ⊢
    cases ev with | construct hargs =>
    exact .construct (evalArgs_lift_backward (evalExpr_lowerBytesPrimExprList_forall2 hspec xs locals) hargs)
  | .constructAs ps t ctor xs, locals, h, h', r, ev => by
    simp only [lowerBytesPrimExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
      map_qualifyExprF] at ev ⊢
    cases ev with | constructAs hargs =>
    exact .constructAs (evalArgs_lift_backward (evalExpr_lowerBytesPrimExprList_forall2 hspec xs locals) hargs)
  | .record hd xs, locals, h, h', r, ev => by
    simp only [lowerBytesPrimExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
      map_qualifyExprF] at ev ⊢
    cases ev with | record hargs =>
    exact .record (evalArgs_lift_backward (evalExpr_lowerBytesPrimExprList_forall2 hspec xs locals) hargs)
  | .update ps xs, locals, h, h', r, ev => by
    simp only [lowerBytesPrimExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
      map_qualifyExprF] at ev ⊢
    cases ev with | update hargs hu =>
    exact .update (evalArgs_lift_backward (evalExpr_lowerBytesPrimExprList_forall2 hspec xs locals) hargs) hu
  | .builtin op xs, locals, h, h', r, ev => by
    simp only [lowerBytesPrimExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
      map_qualifyExprF] at ev ⊢
    cases ev with | builtin hargs hap =>
    exact .builtin (evalArgs_lift_backward (evalExpr_lowerBytesPrimExprList_forall2 hspec xs locals) hargs) hap
  | .repeat x n, locals, h, h', r, ev => by
    simp only [lowerBytesPrimExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | «repeat» evx =>
    exact .«repeat» (evalExpr_lowerBytesPrimExpr_backward hspec x locals _ _ _ evx)
  | .index x i, locals, h, h', r, ev => by
    simp only [lowerBytesPrimExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | index evx hp =>
    exact .index (evalExpr_lowerBytesPrimExpr_backward hspec x locals _ _ _ evx) hp
  | .slice x a b, locals, h, h', r, ev => by
    simp only [lowerBytesPrimExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | slice evx hs =>
    exact .slice (evalExpr_lowerBytesPrimExpr_backward hspec x locals _ _ _ evx) hs
  | .member x f, locals, h, h', r, ev => by
    simp only [lowerBytesPrimExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | member evx hm =>
    exact .member (evalExpr_lowerBytesPrimExpr_backward hspec x locals _ _ _ evx) hm
  | .project x i, locals, h, h', r, ev => by
    simp only [lowerBytesPrimExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | project evx hp =>
    exact .project (evalExpr_lowerBytesPrimExpr_backward hspec x locals _ _ _ evx) hp
  | .store x, locals, h, h', r, ev => by
    simp only [lowerBytesPrimExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | store evx =>
    exact .store (evalExpr_lowerBytesPrimExpr_backward hspec x locals _ _ _ evx)
  | .load x, locals, h, h', r, ev => by
    simp only [lowerBytesPrimExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | load evx hl =>
    exact .load (evalExpr_lowerBytesPrimExpr_backward hspec x locals _ _ _ evx) hl
  | .hint ty x ch, locals, h, h', r, ev => by
    simp only [lowerBytesPrimExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | hint evx ht =>
    exact .hint (evalExpr_lowerBytesPrimExpr_backward hspec x locals _ _ _ evx) ht
  | .neg x, locals, h, h', r, ev => by
    simp only [lowerBytesPrimExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | neg evx ho =>
    exact .neg (evalExpr_lowerBytesPrimExpr_backward hspec x locals _ _ _ evx) ho
  | .binary op x y, locals, h, h', r, ev => by
    simp only [lowerBytesPrimExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | binary evl evr ho =>
    exact .binary (evalExpr_lowerBytesPrimExpr_backward hspec x locals _ _ _ evl)
      (evalExpr_lowerBytesPrimExpr_backward hspec y locals _ _ _ evr) ho
  | .letValue pat x b, locals, h, h', r, ev => by
    simp only [lowerBytesPrimExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | letValue evx hm evb =>
    exact .letValue (evalExpr_lowerBytesPrimExpr_backward hspec x locals _ _ _ evx) hm
      (evalExpr_lowerBytesPrimExpr_backward hspec b _ _ _ _ evb)
  | .matchValue s arms, locals, h, h', r, ev => by
    simp only [lowerBytesPrimExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
      map_qualifyArmsF] at ev ⊢
    cases ev with | matchValue evs hsel evbr =>
    obtain ⟨body, hsel', hbr⟩ :=
      selectArm_lift_backward (evalExpr_lowerBytesPrimArms_forall2 hspec arms) hsel
    exact .matchValue (evalExpr_lowerBytesPrimExpr_backward hspec s locals _ _ _ evs)
      hsel' (hbr _ _ _ _ evbr)
  | .literal _, _, _, _, _, ev => ev
  | .var _, _, _, _, _, ev => ev
  | .global _ _, _, _, _, _, ev => ev
  | .control _ _, _, _, _, _, ev => ev

theorem evalExpr_lowerBytesPrimExprList_forall2 {wOrig : World F}
    {bindings : List BytesPrimBinding} {inlineOps : Bool}
    (hspec : BytesPrimIntrinsicWorld wOrig bindings) :
    ∀ (xs : List Expr) (locals : Environment F Nat),
      List.Forall₂ (fun x x' =>
        ∀ h h' r,
          EvalExpr wOrig [] locals (qualifyExprF F x') h r h' →
          EvalExpr wOrig [] locals (qualifyExprF F x) h r h')
        xs (lowerBytesPrimExprList bindings inlineOps xs)
  | [], _ => .nil
  | x :: xs, locals =>
    .cons (fun h h' r ev => evalExpr_lowerBytesPrimExpr_backward hspec x locals h h' r ev)
      (evalExpr_lowerBytesPrimExprList_forall2 hspec xs locals)

theorem evalExpr_lowerBytesPrimArms_forall2 {wOrig : World F}
    {bindings : List BytesPrimBinding} {inlineOps : Bool}
    (hspec : BytesPrimIntrinsicWorld wOrig bindings) :
    ∀ (arms : List (Pat × Expr)),
      List.Forall₂ (fun a a' => a.1 = a'.1 ∧
        ∀ bs h1 h2 r,
          EvalExpr wOrig [] bs (qualifyExprF F a'.2) h1 r h2 →
          EvalExpr wOrig [] bs (qualifyExprF F a.2) h1 r h2)
        arms (lowerBytesPrimArms bindings inlineOps arms)
  | [] => .nil
  | (_, b) :: rest =>
    .cons ⟨rfl, fun bs h1 h2 r ev => evalExpr_lowerBytesPrimExpr_backward hspec b bs h1 h2 r ev⟩
      (evalExpr_lowerBytesPrimArms_forall2 hspec rest)

end

private theorem findDigestWordsDesc_nil (ty : Lower.Ty) : findDigestWordsDesc [] ty = none := by
  unfold findDigestWordsDesc
  dsimp only
  split <;> simp [List.find?]

private theorem findBoolEnumDesc_nil (ty : Lower.Ty) : findBoolEnumDesc [] ty = none := by
  unfold findBoolEnumDesc
  split <;> simp [List.find?]

private theorem findQuadFieldDesc_nil (ty : Lower.Ty) : findQuadFieldDesc [] ty = none := by
  unfold findQuadFieldDesc
  dsimp only
  split <;> simp [List.find?]

private theorem findAddr64Desc_nil (ty : Lower.Ty) : findAddr64Desc [] ty = none := by
  unfold findAddr64Desc
  dsimp only
  split <;> simp [List.find?]

private theorem wrapBoolResult?_nil (resTy : Lower.Ty) (e : Expr) :
    wrapBoolResult? [] resTy e = if resTy == .field then some e else none := by
  simp [wrapBoolResult?, findBoolEnumDesc_nil]

private theorem wrapQuadResult?_nil (resTy : Lower.Ty) (e : Expr) :
    wrapQuadResult? [] resTy e =
      if resTy == .tuple [.field, .field, .field, .field] then some e else none := by
  simp [wrapQuadResult?, findQuadFieldDesc_nil]

private theorem bytesPrimOpBody_nil_enums_inv {op : BytesPrimOp}
    {params : List (String × Lower.Ty)} {resTy : Lower.Ty} {body' : Expr}
    (h : bytesPrimOpBody op params resTy [] = some body') :
    ∃ op' : BytesPrimOp,
      (op' = op ∨ op.allowsAlt op' = true) ∧
      params.length = op'.arity ∧
      body' = callE op'.qualifiedCall (params.map fun p => vE p.1) := by
  unfold bytesPrimOpBody at h
  split at h
  · cases h
  · split at h
    · next hcanon =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hcanon
      injection h with heq; subst heq
      have hlen : params.length = op.arity := by
        have := congrArg List.length hcanon.1
        simpa [BytesPrimOp.canonicalParamTys_length] using this
      exact ⟨op, Or.inl rfl, hlen, rfl⟩
    · split at h
      · simp only [findDigestWordsDesc_nil, wrapBoolResult?_nil] at h
        split at h
        · split at h
          · injection h with heq; subst heq; exact ⟨.addrEq, Or.inl rfl, rfl, rfl⟩
          · cases h
        · split at h
          · split at h
            · injection h with heq; subst heq; exact ⟨.bytesEq8, Or.inr rfl, rfl, rfl⟩
            · cases h
          · cases h
      · simp only [findDigestWordsDesc_nil, wrapBoolResult?_nil] at h
        split at h
        · split at h
          · injection h with heq; subst heq; exact ⟨.digestWordsEq, Or.inl rfl, rfl, rfl⟩
          · cases h
        · cases h
      · simp only [wrapQuadResult?_nil, List.any_nil, Bool.and_false, Bool.false_eq_true,
          ↓reduceIte] at h
        split at h
        · split at h
          · injection h with heq; subst heq; exact ⟨.byteCrumbs4, Or.inl rfl, rfl, rfl⟩
          · cases h
        · cases h
      · simp only [findDigestWordsDesc_nil] at h
        split at h <;> cases h
      · simp only [findDigestWordsDesc_nil] at h
        split at h <;> cases h
      · simp only [findDigestWordsDesc_nil] at h
        split at h
        · cases h
        · split at h <;> cases h
      · simp only [findDigestWordsDesc_nil] at h
        split at h
        · cases h
        · split at h <;> cases h
      · simp only [wrapBoolResult?_nil] at h
        split at h
        · split at h
          · injection h with heq; subst heq; exact ⟨.bytesEq8, Or.inl rfl, rfl, rfl⟩
          · cases h
        · cases h
      · split at h
        · injection h with heq; subst heq; exact ⟨.u64ToStream, Or.inr rfl, rfl, rfl⟩
        · cases h
      · split at h
        · injection h with heq; subst heq; exact ⟨.u64FromStream, Or.inr rfl, rfl, rfl⟩
        · cases h
      · simp only [findDigestWordsDesc_nil] at h; cases h
      · simp only [findDigestWordsDesc_nil] at h; cases h
      · simp only [findDigestWordsDesc_nil] at h; cases h
      · simp only [findDigestWordsDesc_nil] at h; cases h
      · simp only [wrapQuadResult?_nil] at h
        split at h
        · injection h with heq; subst heq; exact ⟨.pack16Mod, Or.inl rfl, rfl, rfl⟩
        · cases h
      · cases h

/-- Function-level backward simulation for `lowerBytesPrimFn` (covering canonical ABI and
permitted `allowsAlt` stream overloads when `enums = []`). -/
theorem evalExpr_lowerBytesPrimFn_backward {wOrig : World F}
    {bindings : List BytesPrimBinding} {inlineOps : Bool}
    (hspec : BytesPrimIntrinsicWorld wOrig bindings)
    {f : Fn}
    (hOrigHas : WorldHasFn wOrig (qualified f.name) (f.params.map Prod.fst) (qualifyExprF F f.body))
    (hOrigPlain : isPlainExpr f.body = true)
    (hnd : (f.params.map Prod.fst).Nodup)
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hlen : args.length = f.params.length)
    (ev : EvalExpr wOrig [] ((f.params.map Prod.fst).zip args)
      (qualifyExprF F (lowerBytesPrimFn bindings inlineOps f []).body) h r h') :
    EvalExpr wOrig [] ((f.params.map Prod.fst).zip args) (qualifyExprF F f.body) h r h' := by
  have hplainQ : isPlainExpr (qualifyExprF F f.body) = true := by
    rw [isPlainExpr_qualifyExprF]; exact hOrigPlain
  unfold lowerBytesPrimFn at ev
  cases hfind : bindings.find? (·.fnName == f.name) with
  | none =>
    rw [hfind] at ev
    exact evalExpr_lowerBytesPrimExpr_backward hspec f.body _ h h' r ev
  | some b =>
    rw [hfind] at ev
    dsimp only at ev
    by_cases htp : f.typeParams.isEmpty = true
    · simp only [htp, ↓reduceIte] at ev
      cases hbody : bytesPrimOpBody b.op f.params f.result [] with
      | none =>
        rw [hbody] at ev
        exact evalExpr_lowerBytesPrimExpr_backward hspec f.body _ h h' r ev
      | some body' =>
        rw [hbody] at ev
        have hbMem : b ∈ bindings := List.mem_of_find?_eq_some hfind
        have hneNil : bindings ≠ [] := List.ne_nil_of_mem hbMem
        have hbNm : b.fnName = f.name := by
          have := List.find?_some hfind; simpa [beq_iff_eq] using this
        have hbSpec := hspec.bindings_ok b hbMem
        obtain ⟨op', hop', hpLen, rfl⟩ := bytesPrimOpBody_nil_enums_inv hbody
        have hlenMap : (f.params.map Prod.fst).length = args.length := by simp [hlen]
        have hlook : ∀ k v, (k, v) ∈ (f.params.map Prod.fst).zip args →
            ((f.params.map Prod.fst).zip args).find? (·.1 == k) = some (k, v) :=
          fun _ _ hm => find_zip_nodup_mem hnd hlenMap hm
        simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
          qualifyName_bytesPrimOp, map_qualifyExprF] at ev
        obtain ⟨vals, hm, eva, hcal⟩ := evalExpr_call_inv ev
        have hmapEq : (f.params.map fun p => vE p.1) = (f.params.map Prod.fst).map vE := by
          rw [List.map_map]; rfl
        rw [hmapEq] at eva
        obtain ⟨rfl, rfl⟩ := evalArgs_paramVars_inv hlook hlenMap eva
        have har : vals.length = op'.arity := hlen.trans hpLen
        have hopSpec := evalFn_bytesPrimOp_sound (hspec.contracts hneNil) hcal
        have hfnOrig : EvalFn wOrig (qualified f.name) vals hm r h' := by
          rw [← hbNm]
          rcases hop' with rfl | halt
          · exact hbSpec.canonical vals hm h' r har hcal hopSpec
          · exact hbSpec.altOp op' vals hm h' r halt har hcal hopSpec
        exact (evalFn_plain_inv hOrigHas hplainQ hfnOrig).2
    · simp only [htp, Bool.false_eq_true, ↓reduceIte] at ev
      exact evalExpr_lowerBytesPrimExpr_backward hspec f.body _ h h' r ev

private theorem lowerBytesPrimFn_name_params (bindings : List BytesPrimBinding)
    (inlineOps : Bool) (f : Fn) (enums : List Aiur.Generic.EnumDecl) :
    (lowerBytesPrimFn bindings inlineOps f enums).name = f.name ∧
    (lowerBytesPrimFn bindings inlineOps f enums).params = f.params := by
  unfold lowerBytesPrimFn
  cases bindings.find? (·.fnName == f.name) with
  | none => exact ⟨rfl, rfl⟩
  | some b =>
    dsimp only
    split
    · split <;> exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩

private theorem bytesPrimOpBody_nil_enums_useIxvm (op : BytesPrimOp)
    (params : List (String × Lower.Ty)) (resTy : Lower.Ty) (u : Bool) :
    bytesPrimOpBody op params resTy [] u = bytesPrimOpBody op params resTy [] false := by
  unfold bytesPrimOpBody
  split
  · rfl
  · split
    · rfl
    · split <;> try rfl
      · simp [findDigestWordsDesc_nil]
      · simp [findDigestWordsDesc_nil]

private theorem lowerBytesPrimFn_nil_enums_useIxvm (bindings : List BytesPrimBinding)
    (inlineOps : Bool) (f : Fn) (u : Bool) :
    lowerBytesPrimFn bindings inlineOps f [] u = lowerBytesPrimFn bindings inlineOps f [] false := by
  unfold lowerBytesPrimFn
  cases bindings.find? (·.fnName == f.name) with
  | none => rfl
  | some b =>
    dsimp only
    split
    · rw [bytesPrimOpBody_nil_enums_useIxvm]
    · rfl

private theorem lowerBytesPrimOpsCore_nil_enums {cfg : BytesPrimConfig}
    (hNoEnums : cfg.enums = []) (fns : List Fn) :
    lowerBytesPrimOpsCore cfg fns =
      let active := activeBytesPrimBindings cfg
      if active.isEmpty then fns
      else fns.map fun f => lowerBytesPrimFn active cfg.inlineOps f [] := by
  unfold lowerBytesPrimOpsCore
  rw [hNoEnums]
  dsimp only
  split
  · rfl
  · have hmap : (fns.map fun f => lowerBytesPrimFn (activeBytesPrimBindings cfg) cfg.inlineOps f [] cfg.useIxvmStreamAdapters) =
        (fns.map fun f => lowerBytesPrimFn (activeBytesPrimBindings cfg) cfg.inlineOps f []) :=
      List.map_congr_left fun f _ => lowerBytesPrimFn_nil_enums_useIxvm _ _ f _
    rw [hmap]
    simp [demandedBytesPrimAdapters]

/-- **Program-Level Backward Soundness for `lowerBytesPrimOpsCore`** over arbitrary
`[Field F] [DecidableEq F]`: every `EvalFn` derivation in the primitive-linked world `wOpt`
simulates backward to `EvalFn` in the pre-intrinsic world `wOrig`. -/
theorem lowerBytesPrimOpsCore_backward {wOpt wOrig : World F}
    {cfg : BytesPrimConfig} {fns : List Fn}
    (hNoEnums : cfg.enums = [])
    (haux : SameAuxWorld wOpt wOrig)
    (hndNames : (fns.map (·.name)).Nodup)
    (hndParams : ∀ f ∈ fns, (f.params.map Prod.fst).Nodup)
    (hPlain : ∀ f ∈ fns, isPlainExpr f.body = true)
    (hOptHas : WorldHasFns wOpt (lowerBytesPrimOpsCore cfg fns))
    (hOrigHas : WorldHasFns wOrig fns)
    (hOrigProv : WorldProvidesFns wOrig fns)
    (hExt : ∀ nm args res,
      (∀ f' ∈ lowerBytesPrimOpsCore cfg fns, qualified f'.name ≠ nm) →
      wOpt.prepare nm args = .ok res → wOrig.prepare nm args = .ok res)
    (hspec : BytesPrimIntrinsicWorld wOrig (activeBytesPrimBindings cfg))
    {nm : String} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn wOpt nm args h r h') :
    EvalFn wOrig nm args h r h' := by
  rw [lowerBytesPrimOpsCore_nil_enums hNoEnums] at hOptHas hExt
  dsimp only at hOptHas hExt
  by_cases hempty : (activeBytesPrimBindings cfg).isEmpty = true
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
  · have he : (activeBytesPrimBindings cfg).isEmpty = false := Bool.eq_false_iff.mpr hempty
    simp only [he, Bool.false_eq_true, ↓reduceIte] at hOptHas hExt
    set active := activeBytesPrimBindings cfg
    have hrel : List.Forall₂ (fun f f' => f'.name = f.name ∧ f'.params = f.params)
        fns (fns.map fun f => lowerBytesPrimFn active cfg.inlineOps f []) := by
      rw [List.forall₂_map_right_iff]
      exact List.forall₂_same.mpr fun f _ => lowerBytesPrimFn_name_params active cfg.inlineOps f []
    have hPlainOpt : ∀ f' ∈ fns.map (fun f => lowerBytesPrimFn active cfg.inlineOps f []),
        isPlainExpr f'.body = true := by
      intro f' hf'
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'
      exact lowerBytesPrimFn_plain active cfg.inlineOps [] false (hPlain f hf)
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
      (lowerBytesPrimFn_name_params active cfg.inlineOps g []).1.symm.trans hnm
    have hgf : g = f := hUnique g f hg hf hgnm
    subst hgf
    exact evalExpr_lowerBytesPrimFn_backward hspec (hOrigHas g hg) (hPlain g hg)
      (hndParams g hg) hlen evBody

/-- **End-to-End Whole-Program Backward Soundness for `lowerBytesPrimOps` + `pruneUnreachable`**
over arbitrary `[Field F] [DecidableEq F]`: composes `InlineFuseProof.pruneUnreachable_backward`
with `lowerBytesPrimOpsCore_backward`. -/
theorem lowerBytesPrimOps_backward {wPruned wMid wOrig : World F}
    {cfg : BytesPrimConfig} {fns : List Fn}
    (hNoEnums : cfg.enums = [])
    (hauxPM : SameAuxWorld wPruned wMid)
    (hauxMO : SameAuxWorld wMid wOrig)
    (hndNames : (fns.map (·.name)).Nodup)
    (hndParams : ∀ f ∈ fns, (f.params.map Prod.fst).Nodup)
    (hPlain : ∀ f ∈ fns, isPlainExpr f.body = true)
    (hPrunedHas : WorldHasFns wPruned (lowerBytesPrimOps cfg fns))
    (hMidHas : WorldHasFns wMid (lowerBytesPrimOpsCore cfg fns))
    (hMidProv : WorldProvidesFns wMid (lowerBytesPrimOpsCore cfg fns))
    (hOrigHas : WorldHasFns wOrig fns)
    (hOrigProv : WorldProvidesFns wOrig fns)
    (hExtPM : ∀ nm args res,
      (∀ f ∈ lowerBytesPrimOps cfg fns, qualified f.name ≠ nm) →
      wPruned.prepare nm args = .ok res → wMid.prepare nm args = .ok res)
    (hExtMO : ∀ nm args res,
      (∀ f' ∈ lowerBytesPrimOpsCore cfg fns, qualified f'.name ≠ nm) →
      wMid.prepare nm args = .ok res → wOrig.prepare nm args = .ok res)
    (hspec : BytesPrimIntrinsicWorld wOrig (activeBytesPrimBindings cfg))
    {nm : String} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn wPruned nm args h r h') :
    EvalFn wOrig nm args h r h' := by
  have evMid : EvalFn wMid nm args h r h' := by
    unfold lowerBytesPrimOps at hPrunedHas hExtPM
    cases hroots : cfg.pruneRoots with
    | none =>
      rw [hroots] at hPrunedHas hExtPM
      have hsub : WorldSub wPruned wMid := by
        refine ⟨hauxPM, fun nm' args' res hprep => ?_⟩
        by_cases hex : ∃ f ∈ lowerBytesPrimOpsCore cfg fns, qualified f.name = nm'
        · obtain ⟨f, hf, rfl⟩ := hex
          rcases res with ⟨types, locals, body⟩
          obtain ⟨rfl, hlen, rfl, rfl⟩ := hPrunedHas f hf args' types locals body hprep
          exact hMidProv f hf args' hlen
        · exact hExtPM nm' args' res (fun f hf heq => hex ⟨f, hf, heq⟩) hprep
      exact evalFn_of_worldSub hsub ev
    | some roots =>
      rw [hroots] at hPrunedHas hExtPM
      exact pruneUnreachable_backward hauxPM hPrunedHas hMidProv hExtPM ev
  exact lowerBytesPrimOpsCore_backward hNoEnums hauxMO hndNames hndParams hPlain
    hMidHas hOrigHas hOrigProv hExtMO hspec evMid

end BackwardSoundness

section ConcreteCorollaries

open IxCC.Lam.Erase.Proof (CheckedProgram)
open IxCC.AiurBackend.TypedWorld (checkTypedWorld)
open IxCC.AiurBackend.TypedBackward (natCoreProgram)
open IxCC.AiurBackend.TypedClaim (typed_entry_source_sound_checked result_fieldNat)
open IxCC.AiurBackend.Claim (Accepted obs_nat)
open IxCC.AiurBackend.Progress (checkShape neverStuck_of_checkShape)

/-- Structural world correspondence connecting a final pruned `BytesPrim`-linked world `wPruned`
back through its unpruned intermediate world `wMid` to the pre-intrinsic world `wOrig`. -/
structure BytesPrimLowerBridge {F : Type} [Field F] [DecidableEq F]
    (wPruned : World F) (cfg : BytesPrimConfig) (fns : List Fn) (wOrig : World F) where
  wMid : World F
  noEnums : cfg.enums = []
  auxPM : SameAuxWorld wPruned wMid
  auxMO : SameAuxWorld wMid wOrig
  ndNames : (fns.map (·.name)).Nodup
  ndParams : ∀ f ∈ fns, (f.params.map Prod.fst).Nodup
  plain : ∀ f ∈ fns, isPlainExpr f.body = true
  prunedHas : WorldHasFns wPruned (lowerBytesPrimOps cfg fns)
  midHas : WorldHasFns wMid (lowerBytesPrimOpsCore cfg fns)
  midProv : WorldProvidesFns wMid (lowerBytesPrimOpsCore cfg fns)
  origHas : WorldHasFns wOrig fns
  origProv : WorldProvidesFns wOrig fns
  extPM : ∀ nm args res,
    (∀ f ∈ lowerBytesPrimOps cfg fns, qualified f.name ≠ nm) →
    wPruned.prepare nm args = .ok res → wMid.prepare nm args = .ok res
  extMO : ∀ nm args res,
    (∀ f' ∈ lowerBytesPrimOpsCore cfg fns, qualified f'.name ≠ nm) →
    wMid.prepare nm args = .ok res → wOrig.prepare nm args = .ok res
  intrinsicWorld : BytesPrimIntrinsicWorld wOrig (activeBytesPrimBindings cfg)

/-- Lift any `EvalFn` derivation across a `BytesPrimLowerBridge`. -/
theorem BytesPrimLowerBridge.backward {F : Type} [Field F] [DecidableEq F]
    {wPruned wOrig : World F} {cfg : BytesPrimConfig} {fns : List Fn}
    (bridge : BytesPrimLowerBridge wPruned cfg fns wOrig)
    {nm : String} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn wPruned nm args h r h') :
    EvalFn wOrig nm args h r h' :=
  lowerBytesPrimOps_backward bridge.noEnums bridge.auxPM bridge.auxMO bridge.ndNames
    bridge.ndParams bridge.plain bridge.prunedHas bridge.midHas bridge.midProv
    bridge.origHas bridge.origProv bridge.extPM bridge.extMO bridge.intrinsicWorld ev

/-- Goldilocks (`p_G`) specialization of `lowerBytesPrimOps_backward`. -/
theorem lowerBytesPrimOps_backward_goldilocks
    {wPruned wOrig : World GLF} {cfg : BytesPrimConfig} {fns : List Fn}
    (bridge : BytesPrimLowerBridge wPruned cfg fns wOrig)
    {nm : String} {args : List (SourceValue GLF)} {h h' : Heap GLF} {r : SourceValue GLF}
    (ev : EvalFn wPruned nm args h r h') :
    EvalFn wOrig nm args h r h' :=
  bridge.backward ev

/-- BN254 `Fr` specialization of `lowerBytesPrimOps_backward`. -/
theorem lowerBytesPrimOps_backward_bn254
    {wPruned wOrig : World Aiur.Library.Field.BN254.F} {cfg : BytesPrimConfig} {fns : List Fn}
    (bridge : BytesPrimLowerBridge wPruned cfg fns wOrig)
    {nm : String} {args : List (SourceValue Aiur.Library.Field.BN254.F)}
    {h h' : Heap Aiur.Library.Field.BN254.F} {r : SourceValue Aiur.Library.Field.BN254.F}
    (ev : EvalFn wPruned nm args h r h') :
    EvalFn wOrig nm args h r h' :=
  bridge.backward ev

/-- BLS12-381 `Fr` specialization of `lowerBytesPrimOps_backward`. -/
theorem lowerBytesPrimOps_backward_bls12381
    {wPruned wOrig : World Aiur.Library.Field.BLS12381.F} {cfg : BytesPrimConfig} {fns : List Fn}
    (bridge : BytesPrimLowerBridge wPruned cfg fns wOrig)
    {nm : String} {args : List (SourceValue Aiur.Library.Field.BLS12381.F)}
    {h h' : Heap Aiur.Library.Field.BLS12381.F} {r : SourceValue Aiur.Library.Field.BLS12381.F}
    (ev : EvalFn wPruned nm args h r h') :
    EvalFn wOrig nm args h r h' :=
  bridge.backward ev

/-- **Direct `Claim.Accepted` Soundness Bridge (Goldilocks)**:
composes an accepted Goldilocks `Claim.Accepted` proof on a `lowerBytesPrimOps`-linked circuit
directly with `BytesPrimLowerBridge` + `TypedClaim` + `Progress.checkShape` (escape-free). -/
theorem accepted_bytesPrim_nat {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {shapeCert : Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lp : LoweredProgram} {bpCfg : BytesPrimConfig}
    (hnc : natCoreProgram f.fir shapeCert = true)
    (hlow : TypedLower.lowerProgram f.fir shapeCert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program GLF} (prepared : Aiur.Modules.Prepared moduleProg)
    {sOrig : Aiur.Generic.Source GLF}
    (hwOrig : checkTypedWorld sOrig lp = true)
    (bridge : BytesPrimLowerBridge prepared.environment.source.world bpCfg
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
      have := congrArg List.length hargs
      simp only [List.length_map] at this
      exact this.symm
    exact neverStuck_of_checkShape (by rw [hlen]; exact hshape)
  obtain ⟨ns, w, hns, hargs, hrepGet, htvr, hsrc⟩ :=
    typed_entry_source_sound_checked hf hnc hlow fieldCompatible64_goldilocks hwOrig hexp evOrig
      hnsPred
  have hretEq : TypedRep.repOf f.fir shapeCert (TypedRep.scanFeatures f.fir) (shapeCert.fn g).ret = retR := by
    rw [hrepGet, Option.some.injEq] at hret
    exact hret
  rw [hretEq] at htvr
  have hvals : as.map ZMod.val = ns := vals_of_fields_zmod natLimit_le_goldilocks hns hargs
  rw [hvals] at hcov ⊢
  obtain ⟨n, hn, rfl, hy⟩ := result_fieldNat hfn htvr hrep
  have hval : y.val = n := by rw [← hy]; exact val_natCast_lt_zmod natLimit_le_goldilocks hn
  obtain ⟨k, v, hrun, hobs⟩ := hsrc hcov
  exact ⟨k, v, hrun, by rw [hval]; exact Eq.trans hobs (obs_nat n)⟩

end ConcreteCorollaries

/-! ## Section 6: Compile-Time Goldilocks Smoke Check -/

private def u8SmokeTemplatesLink : Aiur.Modules.Program Nat :=
  let byteTables : List (Aiur.Generic.Table Nat) :=
    [ ⟨"byte_inputs", .tuple [.field], (List.range 256).map fun x => .tuple [.literal x]⟩
    , ⟨"byte_values", .named "U8" [], (List.range 256).map .literal⟩
    , ⟨"byte_bits", .array .field 8, (List.range 256).map fun x =>
        .array ((List.range 8).map fun i => .literal ((x / 2 ^ i) % 2))⟩ ]
  { Aiur.Library.U8.templates with
    modules := Aiur.Library.U8.templates.modules.map fun m =>
      { m with body := match m.body with
        | .definitions d => .definitions { d with
            program.tables := d.program.tables.map fun t =>
              match byteTables.find? (·.name == t.name) with
              | some st => st
              | none => t }
        | body => body } }

/-- End-to-end Goldilocks smoke check exercising `lowerBytesPrimProgram` across all 16
`BytesPrimOp`s (covering canonical ABIs AND monomorphic `DigestWords`, `Bool`, and `Quad4`
struct/enum adapters, plus fail-closed `Prog::Obj` rejection), linking with `bytesPrimModule`,
running `Aiur.Modules.prepare`, and checking `World.checkFunctions`, `checkU8BitDecompTable`,
`checkBlake3Functions`, `checkIxvmIOFunctions`, and `checkBytesPrimFunctions`. -/
def smokeCheckBytesPrimLink : String :=
  let dwTy : Lower.Ty := .named "DW" []
  let boolTy : Lower.Ty := .named "MyBool" []
  let quadTy : Lower.Ty := .named "Quad4" []
  let objTy : Lower.Ty := .named "Obj" []
  let enums : List Aiur.Generic.EnumDecl :=
    [ { name := "DW", constructors := [{ name := "mk", fields := List.replicate 8 .field }] }
    , { name := "MyBool", constructors := [{ name := "False", fields := [] }, { name := "True", fields := [] }] }
    , { name := "Quad4", constructors := [{ name := "mk", fields := List.replicate 4 .field }] }
    , { name := "Obj", constructors := [{ name := "N", fields := [.field] }] } ]
  let dummyDW : Expr := .construct "DW" (some []) "mk" (List.replicate 8 (litE 0))
  let dummyBool : Expr := .construct "MyBool" (some []) "False" []
  let dummyQuad : Expr := .construct "Quad4" (some []) "mk" (List.replicate 4 (litE 0))
  let dummyStream : Expr := .store (.construct "Lists::Node" (some [u8Ty]) "Nil" [])
  let dummyAddr : Expr := .store (.array (List.replicate 32 (callE "UInt8::from_field" [litE 0])))
  let dummyU64 : Expr := callE "UInt64::from_field" [litE 0]
  let fns : List Fn :=
    [ { name := "fn_d2a", params := [("d", dwTy)], result := addressRefTy, isInline := false, body := dummyAddr }
    , { name := "fn_aeq", params := [("a", addressRefTy), ("b", addressRefTy)], result := boolTy, isInline := false, body := dummyBool }
    , { name := "fn_a2d", params := [("a", addressRefTy)], result := dwTy, isInline := false, body := dummyDW }
    , { name := "fn_dweq", params := [("a", dwTy), ("b", dwTy)], result := boolTy, isInline := false, body := dummyBool }
    , { name := "fn_crumbs", params := [("b", .field)], result := quadTy, isInline := false, body := dummyQuad }
    , { name := "fn_crumbs_obj", params := [("b", objTy)], result := quadTy, isInline := false, body := dummyQuad }
    , { name := "fn_d2s", params := [("d", dwTy)], result := byteStreamTy, isInline := false, body := dummyStream }
    , { name := "fn_pre", params := [("d", dwTy), ("t", byteStreamTy)], result := byteStreamTy, isInline := false, body := dummyStream }
    , { name := "fn_a2s", params := [("a", addressRefTy)], result := byteStreamTy, isInline := false, body := dummyStream }
    , { name := "fn_beq8", params := [("a", byteStreamTy), ("b", byteStreamTy)], result := boolTy, isInline := false, body := dummyBool }
    , { name := "fn_u2l", params := [("x", .field)], result := u64Ty, isInline := false, body := dummyU64 }
    , { name := "fn_ufr", params := [("u", u64Ty)], result := .field, isInline := false, body := litE 0 }
    , { name := "fn_u2s", params := [("x", .field), ("t", byteStreamTy)], result := byteStreamTy, isInline := false, body := dummyStream }
    , { name := "fn_ufs", params := [("s", byteStreamTy)], result := .tuple [.field, .field, byteStreamTy], isInline := false
        body := .tuple [litE 0, litE 0, dummyStream] }
    , { name := "fn_b3l", params := [("d", dwTy)], result := dwTy, isInline := false, body := dummyDW }
    , { name := "fn_b3n", params := [("l", dwTy), ("r", dwTy)], result := dwTy, isInline := false, body := dummyDW }
    , { name := "fn_b3p", params := [("tb", .field), ("ib", .field), ("hc", .field), ("cb", .field), ("b", dwTy)]
        result := dwTy, isInline := false, body := dummyDW }
    , { name := "main0"
        params := [("x", .field), ("w0", .field), ("w1", .field), ("w2", .field), ("w3", .field),
                   ("w4", .field), ("w5", .field), ("w6", .field), ("w7", .field)]
        result := .field, isInline := false
        body :=
          letE "dw" (.construct "DW" (some []) "mk"
            [vE "w0", vE "w1", vE "w2", vE "w3", vE "w4", vE "w5", vE "w6", vE "w7"]) <|
          letE "a1" (callE "fn_d2a" [vE "dw"]) <|
          letE "eqA" (callE "fn_aeq" [vE "a1", vE "a1"]) <|
          letE "dw2" (callE "fn_a2d" [vE "a1"]) <|
          letE "eqD" (callE "fn_dweq" [vE "dw", vE "dw2"]) <|
          letE "q" (callE "fn_crumbs" [vE "x"]) <|
          letE "qo" (callE "fn_crumbs_obj" [Lower.natE (vE "x")]) <|
          letE "s1" (callE "fn_d2s" [vE "dw"]) <|
          letE "s2" (callE "fn_pre" [vE "dw2", vE "s1"]) <|
          letE "s3" (callE "fn_a2s" [vE "a1"]) <|
          letE "eqS" (callE "fn_beq8" [vE "s2", vE "s3"]) <|
          letE "u" (callE "fn_u2l" [vE "x"]) <|
          letE "ux" (callE "fn_ufr" [vE "u"]) <|
          letE "s4" (callE "fn_u2s" [vE "x", vE "s1"]) <|
          .letValue (.tuple [.bind "okU", .bind "uv", .wildcard]) (callE "fn_ufs" [vE "s4"]) <|
          letE "hL" (callE "fn_b3l" [vE "dw"]) <|
          letE "hN" (callE "fn_b3n" [vE "hL", vE "dw2"]) <|
          letE "hP" (callE "fn_b3p" [vE "x", vE "x", litE 1, vE "x", vE "hN"]) <|
          letE "bA" (matchE (vE "eqA")
            [(.construct (.named "MyBool" []) "False" [], litE 0),
             (.construct (.named "MyBool" []) "True" [], litE 1)]) <|
          letE "bD" (matchE (vE "eqD")
            [(.construct (.named "MyBool" []) "False" [], litE 0),
             (.construct (.named "MyBool" []) "True" [], litE 1)]) <|
          letE "bS" (matchE (vE "eqS")
            [(.construct (.named "MyBool" []) "False" [], litE 0),
             (.construct (.named "MyBool" []) "True" [], litE 1)]) <|
          letE "q0" (matchE (vE "q")
            [(.construct (.named "Quad4" []) "mk" [.bind "c0", .wildcard, .wildcard, .wildcard], vE "c0")]) <|
          letE "qo0" (matchE (vE "qo")
            [(.construct (.named "Quad4" []) "mk" [.bind "co0", .wildcard, .wildcard, .wildcard], vE "co0")]) <|
          letE "p0" (matchE (vE "hP")
            [(.construct (.named "DW" []) "mk"
              [.bind "d0", .wildcard, .wildcard, .wildcard, .wildcard, .wildcard, .wildcard, .wildcard],
              vE "d0")]) <|
          addE (vE "bA") (addE (vE "bD") (addE (vE "bS") (addE (vE "ux")
            (addE (vE "okU") (addE (vE "uv") (addE (vE "q0") (addE (vE "qo0") (vE "p0")))))))) } ]
  let objRejected : Bool :=
    (bytesPrimOpBody .addrEq [("a", objTy), ("b", objTy)] .field enums).isNone &&
    (bytesPrimOpBody .digestWordsEq [("a", dwTy), ("b", dwTy)] objTy enums).isNone &&
    (bytesPrimOpBody .byteCrumbs4 [("b", objTy)] objTy enums).isNone &&
    (bytesPrimOpBody .byteCrumbs4 [("b", objTy)] quadTy []).isNone
  if !objRejected then "fail: obj_not_rejected"
  else
    let lp0 : LoweredProgram :=
      { program := { functions := fns, enums := enums }
        tier := .u64
        exportReps := [.nat Lower.natLimit]
        demand := {}
        cert := default }
    let cfg : BytesPrimConfig :=
      { bindings :=
          [ { fnName := "fn_d2a", op := .digestToAddr }
          , { fnName := "fn_aeq", op := .addrEq }
          , { fnName := "fn_a2d", op := .addrToDigest }
          , { fnName := "fn_dweq", op := .digestWordsEq }
          , { fnName := "fn_crumbs", op := .byteCrumbs4 }
          , { fnName := "fn_crumbs_obj", op := .byteCrumbs4 }
          , { fnName := "fn_d2s", op := .digestToStream }
          , { fnName := "fn_pre", op := .prependDigest }
          , { fnName := "fn_a2s", op := .addrToStream, canInline := true }
          , { fnName := "fn_beq8", op := .bytesEq8 }
          , { fnName := "fn_u2l", op := .u64ToLe, canInline := true }
          , { fnName := "fn_ufr", op := .u64FromLe, canInline := true }
          , { fnName := "fn_u2s", op := .u64ToStream, canInline := true }
          , { fnName := "fn_ufs", op := .u64FromStream, canInline := true }
          , { fnName := "fn_b3l", op := .blake3HashLeaf33 }
          , { fnName := "fn_b3n", op := .blake3HashNode65 }
          , { fnName := "fn_b3p", op := .blake3HashProj } ]
        enableBytes := true
        enableBlake3Fixed := true
        inlineOps := true
        enums := enums }
    let lp1 := lowerBytesPrimProgram cfg lp0
    if !usesBytesPrimLibrary lp1.program.functions then "fail: usesBytesPrimLibrary"
    else if !lp1.program.functions.all (fun f => isPlainExpr f.body) then "fail: not_plain"
    else
      let progMod : Aiur.Modules.Program Nat :=
        { modules := [{ name := moduleName, body := .definitions { program := lp1.program } }] }
      let modProg : Aiur.Modules.Program Aiur.Library.U32.Goldilocks.F :=
        ((((((((((u8SmokeTemplatesLink.append Aiur.Library.U32.declarations).append
            Aiur.Library.U64.declarations).append
            Aiur.Library.List.declarations).append
            Aiur.Library.Field.declarations).append
            Aiur.Library.Bytes.declarations).append
            Aiur.Library.Blake3.declarations).append
            Aiur.Library.Blake2b512.declarations).append
            WitnessIO.ixvmIOModule).append
            bytesPrimModule).append
            progMod).toField _
      match Aiur.Modules.prepare modProg ["Prog::main0"] with
      | .error e => s!"prepare_error: {e}"
      | .ok prep =>
        let s := prep.environment.source
        if !World.checkFunctions s lp1.program then
          s!"fail: checkFunctions {reprStr (World.failing s lp1.program)}"
        else if !checkU8BitDecompTable s then "fail: checkU8BitDecompTable"
        else if !checkBlake3Functions s then "fail: checkBlake3Functions"
        else if !checkIxvmIOFunctions s then "fail: checkIxvmIOFunctions"
        else if !checkBytesPrimFunctions s then "fail: checkBytesPrimFunctions"
        else "ok"

#guard smokeCheckBytesPrimLink == "ok"

/-! ## Section 7: Kernel-Checked Axiom Fences (`⊆ [propext, Classical.choice, Quot.sound]`) -/

section AxiomFences

/-- info: 'IxCC.AiurBackend.BytesPrimLink.lowerBytesPrimOps_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerBytesPrimOps_plain

/-- info: 'IxCC.AiurBackend.BytesPrimLink.checkBytesPrimLinkedWorld_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkBytesPrimLinkedWorld_sound

/-- info: 'IxCC.AiurBackend.BytesPrimLink.evalFn_bytesPrimOp_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalFn_bytesPrimOp_sound

/-- info: 'IxCC.AiurBackend.BytesPrimLink.lowerBytesPrimOpsCore_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerBytesPrimOpsCore_backward

/-- info: 'IxCC.AiurBackend.BytesPrimLink.lowerBytesPrimOps_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerBytesPrimOps_backward

/-- info: 'IxCC.AiurBackend.BytesPrimLink.lowerBytesPrimOps_backward_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerBytesPrimOps_backward_goldilocks

/-- info: 'IxCC.AiurBackend.BytesPrimLink.lowerBytesPrimOps_backward_bn254' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerBytesPrimOps_backward_bn254

/-- info: 'IxCC.AiurBackend.BytesPrimLink.lowerBytesPrimOps_backward_bls12381' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerBytesPrimOps_backward_bls12381

/-- info: 'IxCC.AiurBackend.BytesPrimLink.accepted_bytesPrim_nat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms accepted_bytesPrim_nat

end AxiomFences

/-! ## Regression `#guard`: `linkedProgramWithBytesPrimNat` preserves `aliasSpec?.extraModule?` (`S5-14`) -/

#guard
  let emptyProg : Aiur.Generic.Program Nat := { functions := [] }
  let extraMod : Aiur.Modules.Module Nat :=
    { name := "CustomAliasMod", body := .definitions { program := emptyProg } }
  let spec : AliasSpec :=
    { entry := "CustomAliasMod::verify"
      modName := "CustomAliasMod"
      fnName := "verify"
      targetEntry := "Prog::main0"
      paramNames := []
      assertOk := false
      hasWrapper := true
      prog := emptyProg
      extraModule? := some extraMod }
  let cfg : LinkConfig := { aliasSpec? := some spec }
  let lp : LoweredProgram :=
    { program := emptyProg, tier := .none, exportReps := [], demand := {}, cert := default }
  (linkedProgramWithBytesPrimNat cfg lp).modules.any (·.name == "CustomAliasMod")

end IxCC.AiurBackend.BytesPrimLink
