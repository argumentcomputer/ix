import IxCCAiur.BigNatLower
import IxCCAiur.FieldLower

/-! # Native arithmetic on canonical single-limb Goldilocks residues -/

namespace IxCC.AiurBackend.GoldilocksLimbMul

open IxCC.Fir
open Lower
open TypedLower (LoweredProgram)
open BigNatLower (limbsTy)

inductive Operation where
  | mul | add
  deriving BEq

private inductive Term where
  | left | right | modulus | combination | residue
  deriving BEq

private def readArg (env : List (Var × Term)) : Arg → Option Term
  | .var v => (env.find? (·.1 == v)).map Prod.snd
  | .lit (.nat n) => if n == FieldLower.goldilocksModulus then some .modulus else none
  | _ => none

private def readRhs (op : Operation) (env : List (Var × Term)) : Rhs → Option Term
  | .arg a => readArg env a
  | .prim .natMod [a,b] =>
    if readArg env a == some .combination && readArg env b == some .modulus then some .residue else none
  | .prim prim [a,b] =>
    let expected := match op with | .mul => IxCC.Lam.Prim.natMul | .add => .natAdd
    if prim == expected && readArg env a == some .left && readArg env b == some .right then
      some .combination
    else none
  | _ => none

private def matchesCode (op : Operation) (env : List (Var × Term)) : Code → Bool
  | .bind x rhs k =>
    match readRhs op env rhs with
    | some v => matchesCode op ((x,v) :: env) k
    | none => false
  | .ret a => readArg env a == some .residue
  | _ => false

/-- Only a straight-line FIR definition of the designated natural operation modulo the exact
Goldilocks order can use the specialization. Any unsupported operation keeps the source body. -/
def matchesOp (op : Operation) (f : Fir.Fun) : Bool :=
  match f.params with
  | [(a,_), (b,_)] => a != b && matchesCode op [(a,.left), (b,.right)] f.body
  | _ => false

abbrev matchesMul := matchesOp .mul
abbrev matchesAdd := matchesOp .add

def decodeName := "_goldilocks_canonical_limb"

def glDecodePrimName := "GlLimbPrim::decode_canonical_limb"

def glLowU64FieldsName := "GlLimbPrim::low_u64_fields"

def glToFieldSlowName := "GlLimbPrim::to_field_slow"

def glToFieldName := "GlLimbPrim::to_field"

/-- Direct `.load`-based body for canonical single-limb Goldilocks decoding.
Parameterized by the limb element type (`UInt64::U64` in the unelaborated module,
`[Field; 8]` after type-alias elaboration). -/
def glDecodePrimBody (limbTy : Lower.Ty) : Expr :=
  let invalid : Expr := .tuple [litE 0, litE 0]
  let nilP : Pat := .construct (.named "Lists::Node" [limbTy]) "Nil" []
  let consP (hd tl : String) : Pat :=
    .construct (.named "Lists::Node" [limbTy]) "Cons" [.bind hd, .bind tl]
  let word :=
    letE "bytes" (callE "UInt64::to_bytes" [vE "word"]) <|
    matchE (callE "Goldilocks::gl_lt_p" [vE "bytes"])
      [(.literal 1, .tuple [litE 1, callE "Goldilocks::gl_val" [vE "bytes"]]), (.wildcard, invalid)]
  matchE (.load (vE "p"))
    [(nilP, .tuple [litE 1, litE 0]),
     (consP "word" "rest",
      matchE (.load (vE "rest"))
        [(nilP, word), (.wildcard, invalid)])]

/-- Direct `.load`-based body extracting the low 64-bit limb of `p` as 8 little-endian `Field`
bytes (all zeros for `Nil`). Parameterized by the limb element type (`UInt64::U64` before
elaboration, `[Field; 8]` after). -/
def glLowU64FieldsBody (limbTy : Lower.Ty) : Expr :=
  let nilP : Pat := .construct (.named "Lists::Node" [limbTy]) "Nil" []
  let consP (hd tl : String) : Pat :=
    .construct (.named "Lists::Node" [limbTy]) "Cons" [.bind hd, .bind tl]
  let zeros : Expr :=
    .array [litE 0, litE 0, litE 0, litE 0, litE 0, litE 0, litE 0, litE 0]
  let fieldsOf (bs : String) : Expr :=
    .array [
      callE "UInt8::to_field" [.index (vE bs) 0],
      callE "UInt8::to_field" [.index (vE bs) 1],
      callE "UInt8::to_field" [.index (vE bs) 2],
      callE "UInt8::to_field" [.index (vE bs) 3],
      callE "UInt8::to_field" [.index (vE bs) 4],
      callE "UInt8::to_field" [.index (vE bs) 5],
      callE "UInt8::to_field" [.index (vE bs) 6],
      callE "UInt8::to_field" [.index (vE bs) 7]
    ]
  matchE (.load (vE "p"))
    [(nilP, zeros),
     (consP "word" "rest",
      letE "bytes" (callE "UInt64::to_bytes" [vE "word"]) (fieldsOf "bytes"))]

/-- Arbitrary-precision slow path reducing `p` modulo `p_GL` and reading its low 64-bit limb as a
Goldilocks `Field` element. -/
def glToFieldSlowBody : Expr :=
  letE "r" (callE "KernelPrim::klimbs_mod"
    [vE "p", BigNatLower.natToKlimbsExpr FieldLower.goldilocksModulus]) <|
  callE "Goldilocks::gl_val"
    [callE "UInt64::to_bytes" [callE "KernelPrim::klimbs_low_u64" [vE "r"]]]

/-- Total `Limbs → Field` reduction modulo `p_GL`: uses the single-limb canonical fast path when
`p < p_GL` and falls back to `to_field_slow` otherwise. -/
def glToFieldBody (qual : String → String) : Expr :=
  .letValue (.tuple [.bind "ok", .bind "v"]) (callE (qual "decode_canonical_limb") [vE "p"]) <|
  matchE (vE "ok")
    [(.literal 1, vE "v"),
     (.wildcard, callE (qual "to_field_slow") [vE "p"])]

/-- Standalone Aiur module providing direct-`.load` Goldilocks limb decoding, total modular
field reduction, and low-word byte extraction. -/
def glLimbPrimModule : Aiur.Modules.Program Nat :=
  { modules :=
      [{ name := "GlLimbPrim"
         body := .definitions
           { program :=
               { functions :=
                   [{ name := "decode_canonical_limb"
                      params := [("p", limbsTy)]
                      result := .tuple [.field, .field]
                      isInline := true
                      body := glDecodePrimBody TypedRep.u64Ty },
                    { name := "low_u64_fields"
                      params := [("p", limbsTy)]
                      result := .array .field 8
                      isInline := true
                      body := glLowU64FieldsBody TypedRep.u64Ty },
                    { name := "to_field_slow"
                      params := [("p", limbsTy)]
                      result := .field
                      isInline := false
                      body := glToFieldSlowBody },
                    { name := "to_field"
                      params := [("p", limbsTy)]
                      result := .field
                      isInline := false
                      body := glToFieldBody id }] } } }] }

/-- Zero-branch canonical `Field → Limbs` encoder: `0` encodes as `klimbs_nil()` and any nonzero
field value encodes as a singleton `klimbs_cons(UInt64::from_bytes(Goldilocks::gl_to_bytes(v)),
klimbs_nil())`. -/
def fastEncodeExpr (v : Expr) : Expr :=
  matchE v
    [(.literal 0, callE "KernelPrim::klimbs_nil" []),
     (.wildcard, callE "KernelPrim::klimbs_cons"
       [callE "UInt64::from_bytes" [callE "Goldilocks::gl_to_bytes" [v]],
        callE "KernelPrim::klimbs_nil" []])]

/-- Return a success flag and native field value. Multi-limb lists and words outside the
canonical interval select the arbitrary-precision body. Nil represents zero. -/
def decodeFn : Fn :=
  { name := decodeName
    params := [("p", limbsTy)]
    result := .tuple [.field, .field]
    isInline := false
    body := callE glDecodePrimName [vE "p"] }

/-- The fallback receives exactly the original input pointers even when the first input fit. -/
def guardedOpBody (op : Operation) (slowName : String) : Expr :=
  let slow := callE slowName [vE "x", vE "y"]
  let bin := match op with | .mul => Aiur.BinOp.mul | .add => .add
  let combined : Expr := .binary bin (vE "a") (vE "b")
  let result :=
    letE "res" combined <|
      matchE (vE "res")
        [(.literal 0, callE "KernelPrim::klimbs_nil" []),
         (.wildcard, callE "KernelPrim::klimbs_cons"
           [callE "UInt64::from_bytes" [callE "Goldilocks::gl_to_bytes" [vE "res"]],
            callE "KernelPrim::klimbs_nil" []])]
  .letValue (.tuple [.bind "okA", .bind "a"]) (callE decodeName [vE "x"]) <|
    matchE (vE "okA")
      [(.literal 1, .letValue (.tuple [.bind "okB", .bind "b"]) (callE decodeName [vE "y"]) <|
        matchE (vE "okB") [(.literal 1, result), (.wildcard, slow)]),
       (.wildcard, slow)]

abbrev guardedBody := guardedOpBody .mul
abbrev guardedAddBody := guardedOpBody .add

/-- Native Goldilocks subtraction on `Limbs` operands via `GlLimbPrim::to_field` and
`fastEncodeExpr`. -/
def guardedSubBody (x y : String) : Expr :=
  letE "_gl_a" (callE glToFieldName [vE x]) <|
  letE "_gl_b" (callE glToFieldName [vE y]) <|
  letE "_gl_res" (.binary .sub (vE "_gl_a") (vE "_gl_b")) <|
  fastEncodeExpr (vE "_gl_res")

/-- Native Goldilocks cubic-extension addition on an unboxed 3-limb struct. -/
def guardedExtAddBody (enumName ctorName : String) (a b : String) : Expr :=
  let patA : Pat := .construct (.named enumName []) ctorName
    [.bind "_gl_a0p", .bind "_gl_a1p", .bind "_gl_a2p"]
  let patB : Pat := .construct (.named enumName []) ctorName
    [.bind "_gl_b0p", .bind "_gl_b1p", .bind "_gl_b2p"]
  matchE (vE a) [(patA,
    matchE (vE b) [(patB,
      letE "_gl_a0" (callE glToFieldName [vE "_gl_a0p"]) <|
      letE "_gl_a1" (callE glToFieldName [vE "_gl_a1p"]) <|
      letE "_gl_a2" (callE glToFieldName [vE "_gl_a2p"]) <|
      letE "_gl_b0" (callE glToFieldName [vE "_gl_b0p"]) <|
      letE "_gl_b1" (callE glToFieldName [vE "_gl_b1p"]) <|
      letE "_gl_b2" (callE glToFieldName [vE "_gl_b2p"]) <|
      letE "_gl_c0" (.binary .add (vE "_gl_a0") (vE "_gl_b0")) <|
      letE "_gl_c1" (.binary .add (vE "_gl_a1") (vE "_gl_b1")) <|
      letE "_gl_c2" (.binary .add (vE "_gl_a2") (vE "_gl_b2")) <|
      .construct enumName (some []) ctorName
        [fastEncodeExpr (vE "_gl_c0"),
         fastEncodeExpr (vE "_gl_c1"),
         fastEncodeExpr (vE "_gl_c2")])])]

/-- Native Goldilocks cubic-extension subtraction on an unboxed 3-limb struct. -/
def guardedExtSubBody (enumName ctorName : String) (a b : String) : Expr :=
  let patA : Pat := .construct (.named enumName []) ctorName
    [.bind "_gl_a0p", .bind "_gl_a1p", .bind "_gl_a2p"]
  let patB : Pat := .construct (.named enumName []) ctorName
    [.bind "_gl_b0p", .bind "_gl_b1p", .bind "_gl_b2p"]
  matchE (vE a) [(patA,
    matchE (vE b) [(patB,
      letE "_gl_a0" (callE glToFieldName [vE "_gl_a0p"]) <|
      letE "_gl_a1" (callE glToFieldName [vE "_gl_a1p"]) <|
      letE "_gl_a2" (callE glToFieldName [vE "_gl_a2p"]) <|
      letE "_gl_b0" (callE glToFieldName [vE "_gl_b0p"]) <|
      letE "_gl_b1" (callE glToFieldName [vE "_gl_b1p"]) <|
      letE "_gl_b2" (callE glToFieldName [vE "_gl_b2p"]) <|
      letE "_gl_c0" (.binary .sub (vE "_gl_a0") (vE "_gl_b0")) <|
      letE "_gl_c1" (.binary .sub (vE "_gl_a1") (vE "_gl_b1")) <|
      letE "_gl_c2" (.binary .sub (vE "_gl_a2") (vE "_gl_b2")) <|
      .construct enumName (some []) ctorName
        [fastEncodeExpr (vE "_gl_c0"),
         fastEncodeExpr (vE "_gl_c1"),
         fastEncodeExpr (vE "_gl_c2")])])]

/-- Native 6-multiplication Karatsuba product in `F_{p_GL}[X]/(X^3 - X - 1)` on an unboxed 3-limb
struct, matching `StarkWire.extMul`. -/
def guardedExtMulBody (enumName ctorName : String) (a b : String) : Expr :=
  let patA : Pat := .construct (.named enumName []) ctorName
    [.bind "_gl_a0p", .bind "_gl_a1p", .bind "_gl_a2p"]
  let patB : Pat := .construct (.named enumName []) ctorName
    [.bind "_gl_b0p", .bind "_gl_b1p", .bind "_gl_b2p"]
  let addE (u v : Expr) : Expr := .binary .add u v
  let subE (u v : Expr) : Expr := .binary .sub u v
  let mulE (u v : Expr) : Expr := .binary .mul u v
  matchE (vE a) [(patA,
    matchE (vE b) [(patB,
      letE "_gl_a0" (callE glToFieldName [vE "_gl_a0p"]) <|
      letE "_gl_a1" (callE glToFieldName [vE "_gl_a1p"]) <|
      letE "_gl_a2" (callE glToFieldName [vE "_gl_a2p"]) <|
      letE "_gl_b0" (callE glToFieldName [vE "_gl_b0p"]) <|
      letE "_gl_b1" (callE glToFieldName [vE "_gl_b1p"]) <|
      letE "_gl_b2" (callE glToFieldName [vE "_gl_b2p"]) <|
      letE "_gl_v0" (mulE (vE "_gl_a0") (vE "_gl_b0")) <|
      letE "_gl_v1" (mulE (vE "_gl_a1") (vE "_gl_b1")) <|
      letE "_gl_v2" (mulE (vE "_gl_a2") (vE "_gl_b2")) <|
      letE "_gl_m01" (subE (subE (mulE (addE (vE "_gl_a0") (vE "_gl_a1"))
        (addE (vE "_gl_b0") (vE "_gl_b1"))) (vE "_gl_v0")) (vE "_gl_v1")) <|
      letE "_gl_m02" (subE (subE (mulE (addE (vE "_gl_a0") (vE "_gl_a2"))
        (addE (vE "_gl_b0") (vE "_gl_b2"))) (vE "_gl_v0")) (vE "_gl_v2")) <|
      letE "_gl_m12" (subE (subE (mulE (addE (vE "_gl_a1") (vE "_gl_a2"))
        (addE (vE "_gl_b1") (vE "_gl_b2"))) (vE "_gl_v1")) (vE "_gl_v2")) <|
      letE "_gl_c0" (addE (vE "_gl_v0") (vE "_gl_m12")) <|
      letE "_gl_c1" (addE (addE (vE "_gl_m01") (vE "_gl_m12")) (vE "_gl_v2")) <|
      letE "_gl_c2" (addE (addE (vE "_gl_m02") (vE "_gl_v1")) (vE "_gl_v2")) <|
      .construct enumName (some []) ctorName
        [fastEncodeExpr (vE "_gl_c0"),
         fastEncodeExpr (vE "_gl_c1"),
         fastEncodeExpr (vE "_gl_c2")])])]

/-- Low 8 little-endian byte extraction from `Limbs` into an unboxed 8-field byte struct. -/
def guardedU64BytesBody (enumName ctorName : String) (x : String) : Expr :=
  letE "_gl_bs" (callE glLowU64FieldsName [vE x]) <|
  .construct enumName (some []) ctorName
    [.index (vE "_gl_bs") 0, .index (vE "_gl_bs") 1,
     .index (vE "_gl_bs") 2, .index (vE "_gl_bs") 3,
     .index (vE "_gl_bs") 4, .index (vE "_gl_bs") 5,
     .index (vE "_gl_bs") 6, .index (vE "_gl_bs") 7]

/-- Little-endian 8-byte struct recombination into a canonical Goldilocks `Limbs` residue. -/
def guardedGlValBytesBody (enumName ctorName : String) (x : String) : Expr :=
  let pat : Pat := .construct (.named enumName []) ctorName
    [.bind "_gl_b0", .bind "_gl_b1", .bind "_gl_b2", .bind "_gl_b3",
     .bind "_gl_b4", .bind "_gl_b5", .bind "_gl_b6", .bind "_gl_b7"]
  let addE (u v : Expr) : Expr := .binary .add u v
  let mulE (u v : Expr) : Expr := .binary .mul u v
  let loE : Expr :=
    addE (addE (addE (vE "_gl_b0") (mulE (litE 256) (vE "_gl_b1")))
               (mulE (litE 65536) (vE "_gl_b2")))
         (mulE (litE 16777216) (vE "_gl_b3"))
  let hiE : Expr :=
    addE (addE (addE (vE "_gl_b4") (mulE (litE 256) (vE "_gl_b5")))
               (mulE (litE 65536) (vE "_gl_b6")))
         (mulE (litE 16777216) (vE "_gl_b7"))
  matchE (vE x) [(pat,
    letE "_gl_lo" loE <|
    letE "_gl_hi" hiE <|
    letE "_gl_res" (addE (vE "_gl_lo") (mulE (litE 4294967296) (vE "_gl_hi"))) <|
    fastEncodeExpr (vE "_gl_res"))]

private def hasLimbSignature (f : Fn) : Bool :=
  f.typeParams.isEmpty && f.params.map Prod.snd == [limbsTy, limbsTy] && f.result == limbsTy

/-- Match a monomorphic single-constructor 3-field `KernelPrim::Limbs` struct (`ExtGl`) in `enums`,
returning `(enumName, ctorName)`. -/
def findExtLimbStruct (enums : List Aiur.Generic.EnumDecl) (ty : Lower.Ty) :
    Option (String × String) :=
  match ty with
  | .named nm [] =>
    match enums.find? (·.name == nm) with
    | some ed =>
      if ed.typeParams.isEmpty then
        match ed.constructors with
        | [c] => if c.fields == [limbsTy, limbsTy, limbsTy] then some (nm, c.name) else none
        | _ => none
      else none
    | none => none
  | _ => none

/-- Match a monomorphic single-constructor 8-field `Field` struct (`U64Bytes`) in `enums`,
returning `(enumName, ctorName)`. -/
def findByteFieldStruct (enums : List Aiur.Generic.EnumDecl) (ty : Lower.Ty) :
    Option (String × String) :=
  match ty with
  | .named nm [] =>
    match enums.find? (·.name == nm) with
    | some ed =>
      if ed.typeParams.isEmpty then
        match ed.constructors with
        | [c] => if c.fields == List.replicate 8 .field then some (nm, c.name) else none
        | _ => none
      else none
    | none => none
  | _ => none

def encodeExtName := "_gl_encode_ext"

def roFoldLoopName (fnName : String) : String := fnName ++ "_rofold_loop"

/-- Aiur enum and constructor names needed to emit a native raw-`Field` `roFold` loop. -/
structure RoFoldAiurLayout where
  u64ListEnum : String
  u64ListNil  : String
  u64ListCons : String
  laneIsPtr   : Bool
  byteEnum    : String
  byteCtor    : String
  extListEnum : String
  extListNil  : String
  extListCons : String
  extEnum     : String
  extCtor     : String
  boolEnum    : String
  boolFalse   : String
  boolTrue    : String
  outEnum     : String
  outCtor     : String
  deriving BEq, DecidableEq, Repr

/-- Out-of-line canonical encoder from 3 raw Goldilocks `Field` values to an unboxed `ExtGl`
struct, called once per accumulator at the end of a `roFold` loop. -/
def encodeExtFn (extEnum extCtor : String) : Fn :=
  { name := encodeExtName
    params := [("c0", .field), ("c1", .field), ("c2", .field)]
    result := .named extEnum []
    isInline := false
    body := .construct extEnum (some []) extCtor
      [fastEncodeExpr (vE "c0"), fastEncodeExpr (vE "c1"), fastEncodeExpr (vE "c2")] }

/-- Decode the current `U64Bytes` lane into `_rf_v` and the current `ExtGl` column weight into
`_rf_w0`, `_rf_w1`, `_rf_w2` (plus Karatsuba sums `_rf_w01`, `_rf_w02`, `_rf_w12`), then continue. -/
def roFoldDecodeLaneWExpr (L : RoFoldAiurLayout) (cont : Expr) : Expr :=
  let addE (u v : Expr) : Expr := .binary .add u v
  let mulE (u v : Expr) : Expr := .binary .mul u v
  let patB : Pat := .construct (.named L.byteEnum []) L.byteCtor
    [.bind "_rf_b0", .bind "_rf_b1", .bind "_rf_b2", .bind "_rf_b3",
     .bind "_rf_b4", .bind "_rf_b5", .bind "_rf_b6", .bind "_rf_b7"]
  let patW : Pat := .construct (.named L.extEnum []) L.extCtor
    [.bind "_rf_w0p", .bind "_rf_w1p", .bind "_rf_w2p"]
  let loE : Expr :=
    addE (addE (addE (vE "_rf_b0") (mulE (litE 256) (vE "_rf_b1")))
               (mulE (litE 65536) (vE "_rf_b2")))
         (mulE (litE 16777216) (vE "_rf_b3"))
  let hiE : Expr :=
    addE (addE (addE (vE "_rf_b4") (mulE (litE 256) (vE "_rf_b5")))
               (mulE (litE 65536) (vE "_rf_b6")))
         (mulE (litE 16777216) (vE "_rf_b7"))
  let laneScrut : Expr := if L.laneIsPtr then .load (vE "_rf_lane") else vE "_rf_lane"
  matchE laneScrut [(patB,
    letE "_rf_lo" loE <|
    letE "_rf_hi" hiE <|
    letE "_rf_v" (addE (vE "_rf_lo") (mulE (litE 4294967296) (vE "_rf_hi"))) <|
    matchE (vE "_rf_w") [(patW,
      letE "_rf_w0" (callE glToFieldName [vE "_rf_w0p"]) <|
      letE "_rf_w1" (callE glToFieldName [vE "_rf_w1p"]) <|
      letE "_rf_w2" (callE glToFieldName [vE "_rf_w2p"]) <|
      letE "_rf_w01" (addE (vE "_rf_w0") (vE "_rf_w1")) <|
      letE "_rf_w02" (addE (vE "_rf_w0") (vE "_rf_w2")) <|
      letE "_rf_w12" (addE (vE "_rf_w1") (vE "_rf_w2")) <|
      cont)])]

/-- Decode one `ExtGl` opening `zVar`, subtract `_rf_v` from its constant term, multiply by
`(_rf_w0, _rf_w1, _rf_w2)` via 6-mul Karatsuba in raw `Field`, and add into `(a0, a1, a2)`,
binding `pfx ++ "_n0"`, `pfx ++ "_n1"`, `pfx ++ "_n2"` before `cont`. -/
def roFoldAccStepExpr (extEnum extCtor zVar a0 a1 a2 pfx : String) (cont : Expr) : Expr :=
  let addE (u v : Expr) : Expr := .binary .add u v
  let subE (u v : Expr) : Expr := .binary .sub u v
  let mulE (u v : Expr) : Expr := .binary .mul u v
  let z0p := pfx ++ "_z0p"; let z1p := pfx ++ "_z1p"; let z2p := pfx ++ "_z2p"
  let z0 := pfx ++ "_z0"; let z1 := pfx ++ "_z1"; let z2 := pfx ++ "_z2"
  let d0 := pfx ++ "_d0"
  let v0 := pfx ++ "_v0"; let v1 := pfx ++ "_v1"; let v2 := pfx ++ "_v2"
  let m01 := pfx ++ "_m01"; let m02 := pfx ++ "_m02"; let m12 := pfx ++ "_m12"
  let n0 := pfx ++ "_n0"; let n1 := pfx ++ "_n1"; let n2 := pfx ++ "_n2"
  let patZ : Pat := .construct (.named extEnum []) extCtor [.bind z0p, .bind z1p, .bind z2p]
  matchE (vE zVar) [(patZ,
    letE z0 (callE glToFieldName [vE z0p]) <|
    letE z1 (callE glToFieldName [vE z1p]) <|
    letE z2 (callE glToFieldName [vE z2p]) <|
    letE d0 (subE (vE z0) (vE "_rf_v")) <|
    letE v0 (mulE (vE "_rf_w0") (vE d0)) <|
    letE v1 (mulE (vE "_rf_w1") (vE z1)) <|
    letE v2 (mulE (vE "_rf_w2") (vE z2)) <|
    letE m01 (subE (subE (mulE (vE "_rf_w01") (addE (vE d0) (vE z1))) (vE v0)) (vE v1)) <|
    letE m02 (subE (subE (mulE (vE "_rf_w02") (addE (vE d0) (vE z2))) (vE v0)) (vE v2)) <|
    letE m12 (subE (subE (mulE (vE "_rf_w12") (addE (vE z1) (vE z2))) (vE v1)) (vE v2)) <|
    letE n0 (addE (vE a0) (addE (vE v0) (vE m12))) <|
    letE n1 (addE (vE a1) (addE (addE (vE m01) (vE m12)) (vE v2))) <|
    letE n2 (addE (vE a2) (addE (addE (vE m02) (vE v1)) (vE v2))) <|
    cont)]

def guardedRoFold2Body (fnName px pz0 pz1 ws : String) : Expr :=
  callE (roFoldLoopName fnName)
    [vE px, vE pz0, vE pz1, vE ws,
     litE 0, litE 0, litE 0, litE 0, litE 0, litE 0]

def guardedRoFold3Body (fnName px pz0 pz1 pz2 ws : String) : Expr :=
  callE (roFoldLoopName fnName)
    [vE px, vE pz0, vE pz1, vE pz2, vE ws,
     litE 0, litE 0, litE 0, litE 0, litE 0, litE 0, litE 0, litE 0, litE 0]

/-- Tail-recursive raw-`Field` loop for 2-point `roFold2ptChecked`. -/
def guardedRoFold2LoopBody (L : RoFoldAiurLayout) (loopName : String) : Expr :=
  let uNilP : Pat := .construct (.named L.u64ListEnum []) L.u64ListNil []
  let uConsP (h t : String) : Pat :=
    .construct (.named L.u64ListEnum []) L.u64ListCons [.bind h, .bind t]
  let eNilP : Pat := .construct (.named L.extListEnum []) L.extListNil []
  let eConsP (h t : String) : Pat :=
    .construct (.named L.extListEnum []) L.extListCons [.bind h, .bind t]
  let failE : Expr :=
    letE "_rf_z" (callE "KernelPrim::klimbs_nil" []) <|
    letE "_rf_ez" (.construct L.extEnum (some []) L.extCtor [vE "_rf_z", vE "_rf_z", vE "_rf_z"]) <|
    .construct L.outEnum (some []) L.outCtor
      [.construct L.boolEnum (some []) L.boolFalse [], vE "_rf_ez", vE "_rf_ez"]
  let okE : Expr :=
    .construct L.outEnum (some []) L.outCtor
      [.construct L.boolEnum (some []) L.boolTrue [],
       callE encodeExtName [vE "_rf_a00", vE "_rf_a01", vE "_rf_a02"],
       callE encodeExtName [vE "_rf_a10", vE "_rf_a11", vE "_rf_a12"]]
  let stepCons : Expr :=
    roFoldDecodeLaneWExpr L <|
    roFoldAccStepExpr L.extEnum L.extCtor "_rf_z0" "_rf_a00" "_rf_a01" "_rf_a02" "_rf_p0" <|
    roFoldAccStepExpr L.extEnum L.extCtor "_rf_z1" "_rf_a10" "_rf_a11" "_rf_a12" "_rf_p1" <|
    callE loopName
      [vE "_rf_pxr", vE "_rf_r0", vE "_rf_r1", vE "_rf_wr",
       vE "_rf_p0_n0", vE "_rf_p0_n1", vE "_rf_p0_n2",
       vE "_rf_p1_n0", vE "_rf_p1_n1", vE "_rf_p1_n2"]
  matchE (.load (vE "_rf_px"))
    [(uNilP,
      matchE (.load (vE "_rf_pz0"))
        [(eNilP,
          matchE (.load (vE "_rf_pz1"))
            [(eNilP, okE), (eConsP "_rf_u1" "_rf_u2", failE)]),
         (eConsP "_rf_u3" "_rf_u4", failE)]),
     (uConsP "_rf_lane" "_rf_pxr",
      matchE (.load (vE "_rf_pz0"))
        [(eNilP, failE),
         (eConsP "_rf_z0" "_rf_r0",
          matchE (.load (vE "_rf_pz1"))
            [(eNilP, failE),
             (eConsP "_rf_z1" "_rf_r1",
              matchE (.load (vE "_rf_ws"))
                [(eNilP,
                  callE loopName
                    [vE "_rf_pxr", vE "_rf_r0", vE "_rf_r1", vE "_rf_ws",
                     vE "_rf_a00", vE "_rf_a01", vE "_rf_a02",
                     vE "_rf_a10", vE "_rf_a11", vE "_rf_a12"]),
                 (eConsP "_rf_w" "_rf_wr", stepCons)])])])]

def guardedRoFold2LoopFn (L : RoFoldAiurLayout) (fnName : String) : Fn :=
  let loopName := roFoldLoopName fnName
  let uTy : Lower.Ty := .ptr (.named L.u64ListEnum [])
  let eTy : Lower.Ty := .ptr (.named L.extListEnum [])
  { name := loopName
    params :=
      [("_rf_px", uTy), ("_rf_pz0", eTy), ("_rf_pz1", eTy), ("_rf_ws", eTy),
       ("_rf_a00", .field), ("_rf_a01", .field), ("_rf_a02", .field),
       ("_rf_a10", .field), ("_rf_a11", .field), ("_rf_a12", .field)]
    result := .named L.outEnum []
    isInline := false
    body := guardedRoFold2LoopBody L loopName }

/-- Tail-recursive raw-`Field` loop for 3-point `roFold3ptChecked`. -/
def guardedRoFold3LoopBody (L : RoFoldAiurLayout) (loopName : String) : Expr :=
  let uNilP : Pat := .construct (.named L.u64ListEnum []) L.u64ListNil []
  let uConsP (h t : String) : Pat :=
    .construct (.named L.u64ListEnum []) L.u64ListCons [.bind h, .bind t]
  let eNilP : Pat := .construct (.named L.extListEnum []) L.extListNil []
  let eConsP (h t : String) : Pat :=
    .construct (.named L.extListEnum []) L.extListCons [.bind h, .bind t]
  let failE : Expr :=
    letE "_rf_z" (callE "KernelPrim::klimbs_nil" []) <|
    letE "_rf_ez" (.construct L.extEnum (some []) L.extCtor [vE "_rf_z", vE "_rf_z", vE "_rf_z"]) <|
    .construct L.outEnum (some []) L.outCtor
      [.construct L.boolEnum (some []) L.boolFalse [], vE "_rf_ez", vE "_rf_ez", vE "_rf_ez"]
  let okE : Expr :=
    .construct L.outEnum (some []) L.outCtor
      [.construct L.boolEnum (some []) L.boolTrue [],
       callE encodeExtName [vE "_rf_a00", vE "_rf_a01", vE "_rf_a02"],
       callE encodeExtName [vE "_rf_a10", vE "_rf_a11", vE "_rf_a12"],
       callE encodeExtName [vE "_rf_a20", vE "_rf_a21", vE "_rf_a22"]]
  let stepCons : Expr :=
    roFoldDecodeLaneWExpr L <|
    roFoldAccStepExpr L.extEnum L.extCtor "_rf_z0" "_rf_a00" "_rf_a01" "_rf_a02" "_rf_p0" <|
    roFoldAccStepExpr L.extEnum L.extCtor "_rf_z1" "_rf_a10" "_rf_a11" "_rf_a12" "_rf_p1" <|
    roFoldAccStepExpr L.extEnum L.extCtor "_rf_z2" "_rf_a20" "_rf_a21" "_rf_a22" "_rf_p2" <|
    callE loopName
      [vE "_rf_pxr", vE "_rf_r0", vE "_rf_r1", vE "_rf_r2", vE "_rf_wr",
       vE "_rf_p0_n0", vE "_rf_p0_n1", vE "_rf_p0_n2",
       vE "_rf_p1_n0", vE "_rf_p1_n1", vE "_rf_p1_n2",
       vE "_rf_p2_n0", vE "_rf_p2_n1", vE "_rf_p2_n2"]
  matchE (.load (vE "_rf_px"))
    [(uNilP,
      matchE (.load (vE "_rf_pz0"))
        [(eNilP,
          matchE (.load (vE "_rf_pz1"))
            [(eNilP,
              matchE (.load (vE "_rf_pz2"))
                [(eNilP, okE), (eConsP "_rf_u1" "_rf_u2", failE)]),
             (eConsP "_rf_u3" "_rf_u4", failE)]),
         (eConsP "_rf_u5" "_rf_u6", failE)]),
     (uConsP "_rf_lane" "_rf_pxr",
      matchE (.load (vE "_rf_pz0"))
        [(eNilP, failE),
         (eConsP "_rf_z0" "_rf_r0",
          matchE (.load (vE "_rf_pz1"))
            [(eNilP, failE),
             (eConsP "_rf_z1" "_rf_r1",
              matchE (.load (vE "_rf_pz2"))
                [(eNilP, failE),
                 (eConsP "_rf_z2" "_rf_r2",
                  matchE (.load (vE "_rf_ws"))
                    [(eNilP,
                      callE loopName
                        [vE "_rf_pxr", vE "_rf_r0", vE "_rf_r1", vE "_rf_r2", vE "_rf_ws",
                         vE "_rf_a00", vE "_rf_a01", vE "_rf_a02",
                         vE "_rf_a10", vE "_rf_a11", vE "_rf_a12",
                         vE "_rf_a20", vE "_rf_a21", vE "_rf_a22"]),
                     (eConsP "_rf_w" "_rf_wr", stepCons)])])])])]

def guardedRoFold3LoopFn (L : RoFoldAiurLayout) (fnName : String) : Fn :=
  let loopName := roFoldLoopName fnName
  let uTy : Lower.Ty := .ptr (.named L.u64ListEnum [])
  let eTy : Lower.Ty := .ptr (.named L.extListEnum [])
  { name := loopName
    params :=
      [("_rf_px", uTy), ("_rf_pz0", eTy), ("_rf_pz1", eTy), ("_rf_pz2", eTy), ("_rf_ws", eTy),
       ("_rf_a00", .field), ("_rf_a01", .field), ("_rf_a02", .field),
       ("_rf_a10", .field), ("_rf_a11", .field), ("_rf_a12", .field),
       ("_rf_a20", .field), ("_rf_a21", .field), ("_rf_a22", .field)]
    result := .named L.outEnum []
    isInline := false
    body := guardedRoFold3LoopBody L loopName }

/-- Extract the Aiur layout of a 2-point or 3-point `roFold*ptChecked` function from `P` and
`enums`. -/
def findRoFoldLayout (P : Fir.Program) (enums : List Aiur.Generic.EnumDecl)
    (arity : Nat) (params : List (String × Lower.Ty)) (retTy : Lower.Ty) :
    Option RoFoldAiurLayout := do
  let tt ← P.known.boolTrue
  let ff ← P.known.boolFalse
  let (it, et) ← Lower.ctorEntry? P tt
  let (if_, ef) ← Lower.ctorEntry? P ff
  unless et.arity == 0 && ef.arity == 0 do none
  let boolTrue := ctorNameOf it et.key
  let boolFalse := ctorNameOf if_ ef.key
  let (tyPx, tyExtList) ← match arity, params with
    | 2, [(_, tPx), (_, t0), (_, t1), (_, tW)] =>
      if t0 == t1 && t0 == tW then some (tPx, t0) else none
    | 3, [(_, tPx), (_, t0), (_, t1), (_, t2), (_, tW)] =>
      if t0 == t1 && t0 == t2 && t0 == tW then some (tPx, t0) else none
    | _, _ => none
  let u64ListEnum ← match tyPx with
    | .ptr (.named nm []) => some nm
    | _ => none
  let extListEnum ← match tyExtList with
    | .ptr (.named nm []) => some nm
    | _ => none
  let outEnum ← match retTy with
    | .named nm [] => some nm
    | _ => none
  let edU ← enums.find? (·.name == u64ListEnum)
  unless edU.typeParams.isEmpty && edU.constructors.length == 2 do none
  let (u64ListNil, u64ListCons, laneTy) ← match edU.constructors with
    | [c0, c1] =>
      if c0.fields.isEmpty then
        match c1.fields with
        | [ht, tt'] => if tt' == tyPx then some (c0.name, c1.name, ht) else none
        | _ => none
      else if c1.fields.isEmpty then
        match c0.fields with
        | [ht, tt'] => if tt' == tyPx then some (c1.name, c0.name, ht) else none
        | _ => none
      else none
    | _ => none
  let (laneIsPtr, byteEnum, byteCtor) ← match laneTy with
    | .ptr tyB =>
      let (be, bc) ← findByteFieldStruct enums tyB
      some (true, be, bc)
    | tyB =>
      let (be, bc) ← findByteFieldStruct enums tyB
      some (false, be, bc)
  let edE ← enums.find? (·.name == extListEnum)
  unless edE.typeParams.isEmpty && edE.constructors.length == 2 do none
  let (extListNil, extListCons, extTy) ← match edE.constructors with
    | [c0, c1] =>
      if c0.fields.isEmpty then
        match c1.fields with
        | [ht, tt'] => if tt' == tyExtList then some (c0.name, c1.name, ht) else none
        | _ => none
      else if c1.fields.isEmpty then
        match c0.fields with
        | [ht, tt'] => if tt' == tyExtList then some (c1.name, c0.name, ht) else none
        | _ => none
      else none
    | _ => none
  let (extEnum, extCtor) ← findExtLimbStruct enums extTy
  let edOut ← enums.find? (·.name == outEnum)
  unless edOut.typeParams.isEmpty do none
  let (outCtor, boolEnum) ← match edOut.constructors with
    | [c] =>
      match c.fields with
      | .named bn [] :: rest =>
        if rest == List.replicate arity extTy then some (c.name, bn) else none
      | _ => none
    | _ => none
  let edBool ← enums.find? (·.name == boolEnum)
  unless edBool.typeParams.isEmpty do none
  unless edBool.constructors.any (fun c => c.name == boolFalse && c.fields.isEmpty) &&
         edBool.constructors.any (fun c => c.name == boolTrue && c.fields.isEmpty) do none
  return {
    u64ListEnum, u64ListNil, u64ListCons, laneIsPtr, byteEnum, byteCtor,
    extListEnum, extListNil, extListCons, extEnum, extCtor,
    boolEnum, boolFalse, boolTrue, outEnum, outCtor
  }

/-- Intrinsic names rewritten in-place without a separate fallback function. -/
def b3IntrinsicNames : List String :=
  [ "field.sub"
  , "goldilocks.ext_add"
  , "goldilocks.ext_sub"
  , "goldilocks.ext_mul"
  , "goldilocks.to_u64_bytes"
  , "field.of_u64_bytes"
  , "goldilocks.ro_fold2pt"
  , "goldilocks.ro_fold3pt" ]

/-- Check whether `f` carries the guarded body emitted by `lowerProgram` for the given in-place
Goldilocks limb intrinsic. -/
def matchesGuardedB3Body (enums : List Aiur.Generic.EnumDecl) (op : String) (f : Fn) : Bool :=
  if !f.typeParams.isEmpty then false
  else match op with
  | "field.sub" =>
    match f.params with
    | [(x, tyX), (y, tyY)] =>
      tyX == limbsTy && tyY == limbsTy && f.result == limbsTy && f.body == guardedSubBody x y
    | _ => false
  | "goldilocks.ext_add" =>
    match f.params, findExtLimbStruct enums f.result with
    | [(a, tyA), (b, tyB)], some (en, cn) =>
      tyA == f.result && tyB == f.result && f.body == guardedExtAddBody en cn a b
    | _, _ => false
  | "goldilocks.ext_sub" =>
    match f.params, findExtLimbStruct enums f.result with
    | [(a, tyA), (b, tyB)], some (en, cn) =>
      tyA == f.result && tyB == f.result && f.body == guardedExtSubBody en cn a b
    | _, _ => false
  | "goldilocks.ext_mul" =>
    match f.params, findExtLimbStruct enums f.result with
    | [(a, tyA), (b, tyB)], some (en, cn) =>
      tyA == f.result && tyB == f.result && f.body == guardedExtMulBody en cn a b
    | _, _ => false
  | "goldilocks.to_u64_bytes" =>
    match f.params, findByteFieldStruct enums f.result with
    | [(x, tyX)], some (en, cn) =>
      tyX == limbsTy && f.body == guardedU64BytesBody en cn x
    | _, _ => false
  | "field.of_u64_bytes" =>
    match f.params with
    | [(x, tyX)] =>
      match findByteFieldStruct enums tyX with
      | some (en, cn) => f.result == limbsTy && f.body == guardedGlValBytesBody en cn x
      | none => false
    | _ => false
  | "goldilocks.ro_fold2pt" =>
    match f.params with
    | [(px, _), (pz0, _), (pz1, _), (ws, _)] =>
      f.body == guardedRoFold2Body f.name px pz0 pz1 ws
    | _ => false
  | "goldilocks.ro_fold3pt" =>
    match f.params with
    | [(px, _), (pz0, _), (pz1, _), (pz2, _), (ws, _)] =>
      f.body == guardedRoFold3Body f.name px pz0 pz1 pz2 ws
    | _ => false
  | _ => false

private inductive TargetOp where
  | mul
  | add
  | sub
  | extAdd
  | extSub
  | extMul
  | toU64Bytes
  | ofU64Bytes
  | roFold2
  | roFold3
  deriving BEq

/-- Rewrite designated Goldilocks limb operations to native guarded wrappers. For `field.mul` and
`field.add`, the original post-lowering function is preserved under a fresh fallback name and no
binding is introduced if that name or the shared decoding helper would shadow an existing function.
The remaining operations (`field.sub`, `goldilocks.ext_{add,sub,mul}`, `goldilocks.to_u64_bytes`,
`field.of_u64_bytes`, `goldilocks.ro_fold{2,3}pt`) are total over arbitrary limbs and replace their
function bodies directly without fallback functions. -/
def lowerProgram (P : Fir.Program) (designated : FunId → Fir.Fun → Bool)
    (lp : LoweredProgram) (designatedAdd : FunId → Fir.Fun → Bool := fun _ _ => false)
    (designatedB3 : String → FunId → Fir.Fun → Bool := fun _ _ _ => false) :
    LoweredProgram := Id.run do
  let fns := lp.program.functions
  let enums := lp.program.enums
  let hasDecode := fns.any (·.name == decodeName)
  let hasEncodeExt := fns.any (·.name == encodeExtName)
  let eligible : List (String × TargetOp) := P.funList.filterMap fun (id, f) =>
    if !hasDecode && designated id f && matchesMul f then some (funName id, .mul)
    else if !hasDecode && designatedAdd id f && matchesAdd f then some (funName id, .add)
    else if designatedB3 "field.sub" id f then some (funName id, .sub)
    else if designatedB3 "goldilocks.ext_add" id f then some (funName id, .extAdd)
    else if designatedB3 "goldilocks.ext_sub" id f then some (funName id, .extSub)
    else if designatedB3 "goldilocks.ext_mul" id f then some (funName id, .extMul)
    else if designatedB3 "goldilocks.to_u64_bytes" id f then some (funName id, .toU64Bytes)
    else if designatedB3 "field.of_u64_bytes" id f then some (funName id, .ofU64Bytes)
    else if !hasEncodeExt && designatedB3 "goldilocks.ro_fold2pt" id f then some (funName id, .roFold2)
    else if !hasEncodeExt && designatedB3 "goldilocks.ro_fold3pt" id f then some (funName id, .roFold3)
    else none
  if eligible.isEmpty then return lp
  let mut newFns := #[]
  let mut changed := false
  let mut needsDecode := false
  let mut encodeExtTarget : Option (String × String) := none
  for f in fns do
    match eligible.lookup f.name with
    | none => newFns := newFns.push f
    | some .mul =>
      let slow := f.name ++ "_goldilocks_limb_fallback"
      if hasLimbSignature f && !fns.any (·.name == slow) then
        newFns := newFns.push {f with name := slow, isInline := false}
        newFns := newFns.push { f with
          params := [("x", limbsTy), ("y", limbsTy)]
          isInline := false
          body := guardedOpBody .mul slow }
        changed := true
        needsDecode := true
      else
        newFns := newFns.push f
    | some .add =>
      let slow := f.name ++ "_goldilocks_limb_add_fallback"
      if hasLimbSignature f && !fns.any (·.name == slow) then
        newFns := newFns.push {f with name := slow, isInline := false}
        newFns := newFns.push { f with
          params := [("x", limbsTy), ("y", limbsTy)]
          isInline := false
          body := guardedOpBody .add slow }
        changed := true
        needsDecode := true
      else
        newFns := newFns.push f
    | some .sub =>
      if hasLimbSignature f then
        newFns := newFns.push { f with
          params := [("x", limbsTy), ("y", limbsTy)]
          isInline := false
          body := guardedSubBody "x" "y" }
        changed := true
      else
        newFns := newFns.push f
    | some .extAdd =>
      match f.params, findExtLimbStruct enums f.result with
      | [(_, tyA), (_, tyB)], some (en, cn) =>
        if f.typeParams.isEmpty && tyA == f.result && tyB == f.result then
          newFns := newFns.push { f with
            params := [("a", f.result), ("b", f.result)]
            isInline := false
            body := guardedExtAddBody en cn "a" "b" }
          changed := true
        else
          newFns := newFns.push f
      | _, _ => newFns := newFns.push f
    | some .extSub =>
      match f.params, findExtLimbStruct enums f.result with
      | [(_, tyA), (_, tyB)], some (en, cn) =>
        if f.typeParams.isEmpty && tyA == f.result && tyB == f.result then
          newFns := newFns.push { f with
            params := [("a", f.result), ("b", f.result)]
            isInline := false
            body := guardedExtSubBody en cn "a" "b" }
          changed := true
        else
          newFns := newFns.push f
      | _, _ => newFns := newFns.push f
    | some .extMul =>
      match f.params, findExtLimbStruct enums f.result with
      | [(_, tyA), (_, tyB)], some (en, cn) =>
        if f.typeParams.isEmpty && tyA == f.result && tyB == f.result then
          newFns := newFns.push { f with
            params := [("a", f.result), ("b", f.result)]
            isInline := false
            body := guardedExtMulBody en cn "a" "b" }
          changed := true
        else
          newFns := newFns.push f
      | _, _ => newFns := newFns.push f
    | some .toU64Bytes =>
      match f.params, findByteFieldStruct enums f.result with
      | [(_, tyX)], some (en, cn) =>
        if f.typeParams.isEmpty && tyX == limbsTy then
          newFns := newFns.push { f with
            params := [("x", limbsTy)]
            isInline := false
            body := guardedU64BytesBody en cn "x" }
          changed := true
        else
          newFns := newFns.push f
      | _, _ => newFns := newFns.push f
    | some .ofU64Bytes =>
      match f.params with
      | [(_, tyX)] =>
        match findByteFieldStruct enums tyX with
        | some (en, cn) =>
          if f.typeParams.isEmpty && f.result == limbsTy then
            newFns := newFns.push { f with
              params := [("x", tyX)]
              isInline := false
              body := guardedGlValBytesBody en cn "x" }
            changed := true
          else
            newFns := newFns.push f
        | none => newFns := newFns.push f
      | _ => newFns := newFns.push f
    | some .roFold2 =>
      let loopNm := roFoldLoopName f.name
      match findRoFoldLayout P enums 2 f.params f.result with
      | some L =>
        let extOk := encodeExtTarget.isNone || encodeExtTarget == some (L.extEnum, L.extCtor)
        if f.typeParams.isEmpty && extOk && !fns.any (·.name == loopNm) then
          match f.params with
          | [(px, _), (pz0, _), (pz1, _), (ws, _)] =>
            newFns := newFns.push (guardedRoFold2LoopFn L f.name)
            newFns := newFns.push { f with
              isInline := false
              body := guardedRoFold2Body f.name px pz0 pz1 ws }
            encodeExtTarget := some (L.extEnum, L.extCtor)
            changed := true
          | _ => newFns := newFns.push f
        else
          newFns := newFns.push f
      | none => newFns := newFns.push f
    | some .roFold3 =>
      let loopNm := roFoldLoopName f.name
      match findRoFoldLayout P enums 3 f.params f.result with
      | some L =>
        let extOk := encodeExtTarget.isNone || encodeExtTarget == some (L.extEnum, L.extCtor)
        if f.typeParams.isEmpty && extOk && !fns.any (·.name == loopNm) then
          match f.params with
          | [(px, _), (pz0, _), (pz1, _), (pz2, _), (ws, _)] =>
            newFns := newFns.push (guardedRoFold3LoopFn L f.name)
            newFns := newFns.push { f with
              isInline := false
              body := guardedRoFold3Body f.name px pz0 pz1 pz2 ws }
            encodeExtTarget := some (L.extEnum, L.extCtor)
            changed := true
          | _ => newFns := newFns.push f
        else
          newFns := newFns.push f
      | none => newFns := newFns.push f
  if !changed then return lp
  let outFns0 := newFns.toList
  let outFns1 := match encodeExtTarget with
    | some (en, cn) => encodeExtFn en cn :: outFns0
    | none => outFns0
  let outFns := if needsDecode then decodeFn :: outFns1 else outFns1
  return {lp with program := {lp.program with functions := outFns}}

end IxCC.AiurBackend.GoldilocksLimbMul
