import IxCCAiur.WitnessIO
import IxCCAiur.WorldCheck
import Aiur.Library.U8
import Aiur.Library.List
import Aiur.Library.Bytes

/-! # Pure ASTs & World Checker for `IxCodec` (`IxCCAiur.CodecPrimCore`) -/

set_option autoImplicit false

namespace IxCC.AiurBackend.CodecPrimSpec

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.AiurBackend.Lower
  (Expr Pat Fn natLimit vE litE letE seqE matchE callE addE subE assertion
   isPlainExpr isPlainList isPlainArms isPlainExpr_map)
open IxCC.AiurBackend.Gadgets
  (FieldCompatible goldilocks_fieldCompatible WorldHasFn
   no_evalExit_of_plain evalFn_plain_inv
   evalExpr_literal_inv evalExpr_var_inv evalExpr_binary_inv
   evalExpr_call_inv evalExpr_call1_inv evalExpr_call2_inv
   evalExpr_tuple2_inv evalExpr_array8_inv evalExpr_let_wildcard_inv
   evalExpr_let_bind_inv evalExpr_let_tuple2_inv evalExpr_let_array8_inv
   evalExpr_let_tuple4_inv evalExpr_assertEq_inv evalExpr_hint_inv)
open IxCC.AiurBackend.TypedGadgets (evalExpr_call3_inv)
open IxCC.AiurBackend.World
  (checkNoFunction checkMap checkTable
   checkNoFunction_sound checkMap_sound checkTable_sound worldHasFn_of_check)
open IxCC.AiurBackend.Backward
  (EvalExprN EvalArgsN EvalFnN evalFnN_plain_inv
   evalExprN_literal_inv evalExprN_var_inv evalExprN_let_bind_inv
   evalExprN_let_wildcard_inv evalExprN_call_inv evalExprN_store_inv
   evalExprN_load_inv evalExprN_binary_inv)
open IxCC.AiurBackend.Blake3Spec
  (byteStreamEnum byteStreamEnum_ctor bv bv_ofNat byte_lt toNat_ofNat_lt
   evalExpr_var_eq evalExpr_load_inv evalExpr_store_inv evalExpr_match_inv
   selectArm_nil_inv selectArm_cons_inv evalExpr_match_lit_wild_inv
   binop_add binop_sub binop_mul)
open IxCC.AiurBackend.WitnessIO
  (u8Ty byteStreamTy ByteStreamRel)



/-! ## Section 2: Standalone Formal Aiur Module `IxCodec` (`codecPrimModule`) -/

section CodecPrimBodies

def mulE (a b : Expr) : Expr := .binary .mul a b
def u8ToF (e : Expr) : Expr := callE "UInt8::to_field" [e]

def listNilE (byteTy : Lower.Ty) : Expr :=
  .store (.construct "Lists::Node" (some [byteTy]) "Nil" [])

def listConsE (byteTy : Lower.Ty) (hd tl : Expr) : Expr :=
  .store (.construct "Lists::Node" (some [byteTy]) "Cons" [hd, tl])

def listNilP (byteTy : Lower.Ty) : Pat :=
  .construct (.named "Lists::Node" [byteTy]) "Nil" []

def listConsP (byteTy : Lower.Ty) (hd tl : String) : Pat :=
  .construct (.named "Lists::Node" [byteTy]) "Cons" [.bind hd, .bind tl]

/-- Chain `Cons` allocations from a list of `UInt8::U8` variable names onto `tail`. -/
def consVarsE (byteTy : Lower.Ty) : List String → Expr → Expr
  | [], tail => tail
  | b :: more, tail => listConsE byteTy (vE b) (consVarsE byteTy more tail)

/-- Pop one byte from stream expression `cur`, jumping to `failExpr` on `Nil`. -/
def popOneE (byteTy : Lower.Ty) (cur : Expr) (bVar rVar : String)
    (failExpr contExpr : Expr) : Expr :=
  matchE (.load cur)
    [(listNilP byteTy, failExpr),
     (listConsP byteTy bVar rVar, contExpr)]

/-- Pop `k` bytes (`bVars`) sequentially from `cur`, binding the final tail to `restVar`,
or returning `failExpr` on EOF at any position. -/
def popBytesE (byteTy : Lower.Ty) (failExpr : Expr) :
    List String → Expr → String → Expr → Expr
  | [], cur, restVar, cont => letE restVar cur cont
  | [bVar], cur, restVar, cont =>
    popOneE byteTy cur bVar restVar failExpr cont
  | bVar :: b2 :: more, cur, restVar, cont =>
    let rTmp := bVar ++ "_r"
    popOneE byteTy cur bVar rTmp failExpr
      (popBytesE byteTy failExpr (b2 :: more) (vE rTmp) restVar cont)

/-- Linear pack of 2 `Field` expressions `b0 + 256*b1`. -/
def pack2F (b0 b1 : Expr) : Expr :=
  addE b0 (mulE (litE 256) b1)

/-- Linear pack of 3 `Field` expressions `b0 + 256*b1 + 65536*b2`. -/
def pack3F (b0 b1 b2 : Expr) : Expr :=
  addE (pack2F b0 b1) (mulE (litE 65536) b2)

/-- Linear pack of 4 `Field` expressions `b0 + 256*b1 + 65536*b2 + 16777216*b3`. -/
def pack4F (b0 b1 b2 b3 : Expr) : Expr :=
  addE (pack3F b0 b1 b2) (mulE (litE 16777216) b3)

/-- Linear pack of 7 `Field` expressions into one `< 2^56` `Field`. -/
def pack7F (b0 b1 b2 b3 b4 b5 b6 : Expr) : Expr :=
  addE (addE (addE (pack4F b0 b1 b2 b3)
    (mulE (litE 4294967296) b4))
    (mulE (litE 1099511627776) b5))
    (mulE (litE 281474976710656) b6)

/-- Sum of `Field` expressions (`0` for empty). -/
def sumExprs : List Expr → Expr
  | [] => litE 0
  | [x] => x
  | x :: xs => addE x (sumExprs xs)

/-- Hint + range-check 7 LE bytes of `valExpr < 2^56` (binding `u0..u7 : U8` and `h0..h7 : Field`,
asserting `h7 = 0` and `pack7F h0..h6 = valExpr`). -/
def decompose56E (valExpr : Expr) (msgZero msgRec : String) (cont : Expr) : Expr :=
  .letValue (.array [.bind "h0", .bind "h1", .bind "h2", .bind "h3",
                     .bind "h4", .bind "h5", .bind "h6", .bind "h7"])
    (.hint (.array .field 8) valExpr "bytes_le") <|
  .letValue (.tuple [.bind "u0", .bind "u1"]) (callE "UInt8::from_fields" [vE "h0", vE "h1"]) <|
  .letValue (.tuple [.bind "u2", .bind "u3"]) (callE "UInt8::from_fields" [vE "h2", vE "h3"]) <|
  .letValue (.tuple [.bind "u4", .bind "u5"]) (callE "UInt8::from_fields" [vE "h4", vE "h5"]) <|
  .letValue (.tuple [.bind "u6", .bind "u7"]) (callE "UInt8::from_fields" [vE "h6", vE "h7"]) <|
  seqE (.builtin (.assertEq (assertion msgZero)) [vE "h7", litE 0]) <|
  seqE (.builtin (.assertEq (assertion msgRec))
    [pack7F (vE "h0") (vE "h1") (vE "h2") (vE "h3") (vE "h4") (vE "h5") (vE "h6"), valExpr]) <|
  cont

/-- `IxCodec::read_u64_le(n: Field, s: Bytes::Stream) -> (Field, Field, Field, Bytes::Stream)`.
Unrolled little-endian unpack for `n ∈ {2, 3, 4, 8}` returning `(ok, lo56, hi8, rest)`. -/
def codecReadU64LeBody (byteTy : Lower.Ty) : Expr :=
  let fail : Expr := .tuple [litE 0, litE 0, litE 0, vE "s"]
  matchE (vE "n")
    [(.literal 2,
      popBytesE byteTy fail ["b0", "b1"] (vE "s") "rest" <|
      .tuple [litE 1, pack2F (u8ToF (vE "b0")) (u8ToF (vE "b1")), litE 0, vE "rest"]),
     (.literal 3,
      popBytesE byteTy fail ["b0", "b1", "b2"] (vE "s") "rest" <|
      .tuple [litE 1, pack3F (u8ToF (vE "b0")) (u8ToF (vE "b1")) (u8ToF (vE "b2")),
              litE 0, vE "rest"]),
     (.literal 4,
      popBytesE byteTy fail ["b0", "b1", "b2", "b3"] (vE "s") "rest" <|
      .tuple [litE 1,
              pack4F (u8ToF (vE "b0")) (u8ToF (vE "b1")) (u8ToF (vE "b2")) (u8ToF (vE "b3")),
              litE 0, vE "rest"]),
     (.literal 8,
      popBytesE byteTy fail ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"] (vE "s") "rest" <|
      .tuple [litE 1,
              pack7F (u8ToF (vE "b0")) (u8ToF (vE "b1")) (u8ToF (vE "b2")) (u8ToF (vE "b3"))
                (u8ToF (vE "b4")) (u8ToF (vE "b5")) (u8ToF (vE "b6")),
              u8ToF (vE "b7"), vE "rest"]),
     (.wildcard, fail)]

/-- Post-pop 8-step `UInt8::raw_add` carry-chain continuation of `IxCodec::read_tag_u64_add`. -/
def codecReadTagU64AddCont : Expr :=
  .letValue (.tuple [.bind "s0", .bind "c0"])
    (callE "UInt8::raw_add" [u8ToF (vE "b0"), mulE (litE 2) (vE "h")]) <|
  .letValue (.tuple [.bind "s1", .bind "c1"])
    (callE "UInt8::raw_add" [u8ToF (vE "b1"), addE (vE "h") (u8ToF (vE "c0"))]) <|
  .letValue (.tuple [.bind "s2", .bind "c2"])
    (callE "UInt8::raw_add" [u8ToF (vE "b2"), addE (litE 1) (u8ToF (vE "c1"))]) <|
  .letValue (.tuple [.bind "s3", .bind "c3"])
    (callE "UInt8::raw_add" [u8ToF (vE "b3"), addE (litE 1) (u8ToF (vE "c2"))]) <|
  .letValue (.tuple [.bind "s4", .bind "c4"])
    (callE "UInt8::raw_add" [u8ToF (vE "b4"), addE (litE 1) (u8ToF (vE "c3"))]) <|
  .letValue (.tuple [.bind "s5", .bind "c5"])
    (callE "UInt8::raw_add" [u8ToF (vE "b5"), u8ToF (vE "c4")]) <|
  .letValue (.tuple [.bind "s6", .bind "c6"])
    (callE "UInt8::raw_add" [u8ToF (vE "b6"), u8ToF (vE "c5")]) <|
  .letValue (.tuple [.bind "s7", .bind "c7"])
    (callE "UInt8::raw_add" [u8ToF (vE "b7"), u8ToF (vE "c6")]) <|
  matchE (u8ToF (vE "c7"))
    [(.literal 0,
      .tuple [litE 1,
              pack7F (u8ToF (vE "s0")) (u8ToF (vE "s1")) (u8ToF (vE "s2")) (u8ToF (vE "s3"))
                (u8ToF (vE "s4")) (u8ToF (vE "s5")) (u8ToF (vE "s6")),
              u8ToF (vE "s7"), vE "rest"]),
     (.wildcard, .tuple [litE 0, litE 0, litE 0, vE "s"])]

/-- `IxCodec::read_tag_u64_add(h: Field, s: Bytes::Stream) -> (Field, Field, Field, Bytes::Stream)`.
Pops 8 LE bytes and adds `tagR5 h = [2*h, h, 1, 1, 1, 0, 0, 0]` via an 8-step `UInt8::raw_add`
carry chain, rejecting overflow (`c7 ≠ 0`) with `(0, 0, 0, s)`. -/
def codecReadTagU64AddBody (byteTy : Lower.Ty) : Expr :=
  let fail : Expr := .tuple [litE 0, litE 0, litE 0, vE "s"]
  popBytesE byteTy fail ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"] (vE "s") "rest"
    codecReadTagU64AddCont

/-- `IxCodec::read_tag_wide(c: Field, h: Field, s: Bytes::Stream) -> (Field, Field, Field, Bytes::Stream)`.
Handles TagN multi-byte wide rungs `c ∈ {0, 1, 2, 3}`. -/
def codecReadTagWideBody (qual : String → String) : Expr :=
  let fail : Expr := .tuple [litE 0, litE 0, litE 0, vE "s"]
  let r2E : Expr := addE (mulE (litE 2) (vE "h")) (mulE (litE 256) (vE "h"))
  let r3E : Expr := addE r2E (litE 65536)
  let r4E : Expr := addE r3E (litE 16777216)
  matchE (vE "c")
    [(.literal 0,
      .letValue (.tuple [.bind "ok", .bind "lo", .wildcard, .bind "rest"])
        (callE (qual "read_u64_le") [litE 2, vE "s"]) <|
      matchE (vE "ok")
        [(.literal 1, .tuple [litE 1, addE r2E (vE "lo"), litE 0, vE "rest"]),
         (.wildcard, fail)]),
     (.literal 1,
      .letValue (.tuple [.bind "ok", .bind "lo", .wildcard, .bind "rest"])
        (callE (qual "read_u64_le") [litE 3, vE "s"]) <|
      matchE (vE "ok")
        [(.literal 1, .tuple [litE 1, addE r3E (vE "lo"), litE 0, vE "rest"]),
         (.wildcard, fail)]),
     (.literal 2,
      .letValue (.tuple [.bind "ok", .bind "lo", .wildcard, .bind "rest"])
        (callE (qual "read_u64_le") [litE 4, vE "s"]) <|
      matchE (vE "ok")
        [(.literal 1, .tuple [litE 1, addE r4E (vE "lo"), litE 0, vE "rest"]),
         (.wildcard, fail)]),
     (.literal 3, callE (qual "read_tag_u64_add") [vE "h", vE "s"]),
     (.wildcard, fail)]

/-- `IxCodec::read_tag_tail(q: Field, h: Field, s: Bytes::Stream) -> (Field, Field, Field, Bytes::Stream)`.
Handles the 2-byte (`q < h`) and wide (`q ≥ h`) rungs of `TagN(0/2/4)`. -/
def codecReadTagTailBody (qual : String → String) (byteTy : Lower.Ty) : Expr :=
  let fail : Expr := .tuple [litE 0, litE 0, litE 0, vE "s"]
  matchE (callE "UInt8::raw_lt" [vE "q", vE "h"])
    [(.literal 1,
      popOneE byteTy (vE "s") "lo" "rest" fail <|
      .tuple [litE 1,
              addE (addE (mulE (litE 2) (vE "h")) (mulE (litE 256) (vE "q"))) (u8ToF (vE "lo")),
              litE 0, vE "rest"]),
     (.wildcard, callE (qual "read_tag_wide") [subE (vE "q") (vE "h"), vE "h", vE "s"])]

/-- `IxCodec::read_tag0(s: Bytes::Stream) -> (Field, Field, Field, Bytes::Stream)`.
Fast-path `b < 128` completes in 1 row (`W1 ≈ 18`). -/
def codecReadTag0Body (qual : String → String) (byteTy : Lower.Ty) : Expr :=
  let fail : Expr := .tuple [litE 0, litE 0, litE 0, vE "s"]
  popOneE byteTy (vE "s") "b" "rest" fail <|
  letE "bf" (u8ToF (vE "b")) <|
  matchE (callE "UInt8::raw_lt" [vE "bf", litE 128])
    [(.literal 1, .tuple [litE 1, vE "bf", litE 0, vE "rest"]),
     (.wildcard,
      .letValue (.tuple [.bind "ok", .bind "lo", .bind "hi", .bind "r"])
        (callE (qual "read_tag_tail") [subE (vE "bf") (litE 128), litE 64, vE "rest"]) <|
      matchE (vE "ok")
        [(.literal 1, .tuple [litE 1, vE "lo", vE "hi", vE "r"]),
         (.wildcard, fail)])]

/-- `IxCodec::read_tag2(s: Bytes::Stream) -> (Field, Field, Field, Field, Bytes::Stream)`.
Single `UInt8::bit_decomposition` lookup (`W1 ≈ 22`); inline `< 32` fast-path in 1 row. -/
def codecReadTag2Body (qual : String → String) (byteTy : Lower.Ty) : Expr :=
  let fail : Expr := .tuple [litE 0, litE 0, litE 0, litE 0, vE "s"]
  popOneE byteTy (vE "s") "b" "rest" fail <|
  .letValue (.array [.bind "k0", .bind "k1", .bind "k2", .bind "k3",
                     .bind "k4", .bind "k5", .bind "k6", .bind "k7"])
    (callE "UInt8::bit_decomposition" [vE "b"]) <|
  letE "flag" (addE (vE "k6") (mulE (litE 2) (vE "k7"))) <|
  letE "low" (addE (addE (addE (addE (vE "k0") (mulE (litE 2) (vE "k1")))
                (mulE (litE 4) (vE "k2"))) (mulE (litE 8) (vE "k3")))
                (mulE (litE 16) (vE "k4"))) <|
  matchE (vE "k5")
    [(.literal 0, .tuple [litE 1, vE "flag", vE "low", litE 0, vE "rest"]),
     (.wildcard,
      .letValue (.tuple [.bind "ok", .bind "lo", .bind "hi", .bind "r"])
        (callE (qual "read_tag_tail") [vE "low", litE 16, vE "rest"]) <|
      matchE (vE "ok")
        [(.literal 1, .tuple [litE 1, vE "flag", vE "lo", vE "hi", vE "r"]),
         (.wildcard, fail)])]

/-- `IxCodec::read_tag4(s: Bytes::Stream) -> (Field, Field, Field, Field, Bytes::Stream)`.
Narrow `ixcc.divmod` bit-split (`W1 = 17`, single `UInt8::from_fields(32 * low, flag)` range-check
plus boolean `k3 * (k3 - 1) = 0`); inline `< 8` fast-path in 1 row. -/
def codecReadTag4Body (qual : String → String) (byteTy : Lower.Ty) : Expr :=
  let fail : Expr := .tuple [litE 0, litE 0, litE 0, litE 0, vE "s"]
  popOneE byteTy (vE "s") "b" "rest" fail <|
  letE "bf" (u8ToF (vE "b")) <|
  .letValue (.tuple [.bind "flag", .bind "rem16"])
    (.hint (.tuple [.field, .field]) (.tuple [vE "bf", litE 16]) "ixcc.divmod") <|
  .letValue (.tuple [.bind "k3", .bind "_low"])
    (.hint (.tuple [.field, .field]) (.tuple [vE "rem16", litE 8]) "ixcc.divmod") <|
  letE "low" (subE (subE (vE "bf") (mulE (litE 16) (vE "flag"))) (mulE (litE 8) (vE "k3"))) <|
  .letValue (.tuple [.wildcard, .wildcard])
    (callE "UInt8::from_fields" [mulE (litE 32) (vE "low"), vE "flag"]) <|
  seqE (.builtin (.assertEq (assertion "codec.read_tag4: k3 bool"))
    [mulE (vE "k3") (subE (vE "k3") (litE 1)), litE 0]) <|
  matchE (vE "k3")
    [(.literal 0, .tuple [litE 1, vE "flag", vE "low", litE 0, vE "rest"]),
     (.wildcard,
      .letValue (.tuple [.bind "ok", .bind "lo", .bind "hi", .bind "r"])
        (callE (qual "read_tag_tail") [vE "low", litE 4, vE "rest"]) <|
      matchE (vE "ok")
        [(.literal 1, .tuple [litE 1, vE "flag", vE "lo", vE "hi", vE "r"]),
         (.wildcard, fail)])]

/-- Pop 4 bytes from `cur`, collapse immediately into 1 LE `UInt32` field `wVar`, bind tail
to `restVar`, and continue with `contExpr` (jumping to `failExpr` on EOF). -/
private def popWord4E (byteTy : Lower.Ty) (cur : Expr) (wVar restVar : String)
    (failExpr contExpr : Expr) : Expr :=
  popBytesE byteTy failExpr ["_b0", "_b1", "_b2", "_b3"] cur restVar <|
  letE wVar (pack4F (u8ToF (vE "_b0")) (u8ToF (vE "_b1")) (u8ToF (vE "_b2")) (u8ToF (vE "_b3")))
    contExpr

/-- `IxCodec::read_addr32(s: Bytes::Stream) -> (Field, [Field; 8], Bytes::Stream)`.
1-row 32-byte unrolled unpack directly from `Bytes::Stream` into 8 LE `UInt32` words
(`W1 ≈ 45`, collapsing every 4 bytes immediately into one `Field` word). -/
def codecReadAddr32Body (byteTy : Lower.Ty) : Expr :=
  let fail : Expr :=
    .tuple [litE 0,
            .array [litE 0, litE 0, litE 0, litE 0, litE 0, litE 0, litE 0, litE 0],
            vE "s"]
  popWord4E byteTy (vE "s") "_w0" "_s1" fail <|
  popWord4E byteTy (vE "_s1") "_w1" "_s2" fail <|
  popWord4E byteTy (vE "_s2") "_w2" "_s3" fail <|
  popWord4E byteTy (vE "_s3") "_w3" "_s4" fail <|
  popWord4E byteTy (vE "_s4") "_w4" "_s5" fail <|
  popWord4E byteTy (vE "_s5") "_w5" "_s6" fail <|
  popWord4E byteTy (vE "_s6") "_w6" "_s7" fail <|
  popWord4E byteTy (vE "_s7") "_w7" "_s8" fail <|
  .tuple [litE 1,
          .array [vE "_w0", vE "_w1", vE "_w2", vE "_w3",
                  vE "_w4", vE "_w5", vE "_w6", vE "_w7"],
          vE "_s8"]

/-- `IxCodec::read_bytes_slice(n: Field, s: Bytes::Stream) -> (Field, Bytes::Stream, Bytes::Stream)`.
8-byte unrolled slice on `Bytes::Stream`. -/
def codecReadBytesSliceBody (qual : String → String) (byteTy : Lower.Ty) : Expr :=
  let fail : Expr := .tuple [litE 0, listNilE byteTy, vE "s"]
  let arm (bs : List String) : Expr :=
    popBytesE byteTy fail bs (vE "s") "rest" <|
    .tuple [litE 1, consVarsE byteTy bs (listNilE byteTy), vE "rest"]
  matchE (vE "n")
    [(.literal 0, .tuple [litE 1, listNilE byteTy, vE "s"]),
     (.literal 1, arm ["b0"]),
     (.literal 2, arm ["b0", "b1"]),
     (.literal 3, arm ["b0", "b1", "b2"]),
     (.literal 4, arm ["b0", "b1", "b2", "b3"]),
     (.literal 5, arm ["b0", "b1", "b2", "b3", "b4"]),
     (.literal 6, arm ["b0", "b1", "b2", "b3", "b4", "b5"]),
     (.literal 7, arm ["b0", "b1", "b2", "b3", "b4", "b5", "b6"]),
     (.wildcard,
      popBytesE byteTy fail ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"] (vE "s") "r8" <|
      .letValue (.tuple [.bind "ok", .bind "tl", .bind "rest"])
        (callE (qual "read_bytes_slice") [subE (vE "n") (litE 8), vE "r8"]) <|
      matchE (vE "ok")
        [(.literal 1,
          .tuple [litE 1,
                  consVarsE byteTy ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"] (vE "tl"),
                  vE "rest"]),
         (.wildcard, .tuple [litE 0, vE "tl", vE "s"])])]

/-- `IxCodec::skip_bytes_n(n: Field, s: Bytes::Stream) -> (Field, Bytes::Stream)`.
8-byte unrolled zero-allocation skip on `Bytes::Stream`. -/
def codecSkipBytesNBody (qual : String → String) (byteTy : Lower.Ty) : Expr :=
  let fail : Expr := .tuple [litE 0, vE "s"]
  let arm (bs : List String) : Expr :=
    popBytesE byteTy fail bs (vE "s") "rest" <| .tuple [litE 1, vE "rest"]
  matchE (vE "n")
    [(.literal 0, .tuple [litE 1, vE "s"]),
     (.literal 1, arm ["b0"]),
     (.literal 2, arm ["b0", "b1"]),
     (.literal 3, arm ["b0", "b1", "b2"]),
     (.literal 4, arm ["b0", "b1", "b2", "b3"]),
     (.literal 5, arm ["b0", "b1", "b2", "b3", "b4"]),
     (.literal 6, arm ["b0", "b1", "b2", "b3", "b4", "b5"]),
     (.literal 7, arm ["b0", "b1", "b2", "b3", "b4", "b5", "b6"]),
     (.wildcard,
      popBytesE byteTy fail ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"] (vE "s") "r8" <|
      .letValue (.tuple [.bind "ok", .bind "rest"])
        (callE (qual "skip_bytes_n") [subE (vE "n") (litE 8), vE "r8"]) <|
      matchE (vE "ok")
        [(.literal 1, .tuple [litE 1, vE "rest"]),
         (.wildcard, fail)])]

/-- `IxCodec::write_u32_le(w: Field, tail: Bytes::Stream) -> Bytes::Stream`.
1-row checked 4-byte LE serializer (`W1 ≈ 18`, 2 `UInt8::from_fields` lookups). -/
def codecWriteU32LeBody (byteTy : Lower.Ty) : Expr :=
  .letValue (.array [.bind "h0", .bind "h1", .bind "h2", .bind "h3",
                     .bind "h4", .bind "h5", .bind "h6", .bind "h7"])
    (.hint (.array .field 8) (vE "w") "bytes_le") <|
  .letValue (.tuple [.bind "u0", .bind "u1"]) (callE "UInt8::from_fields" [vE "h0", vE "h1"]) <|
  .letValue (.tuple [.bind "u2", .bind "u3"]) (callE "UInt8::from_fields" [vE "h2", vE "h3"]) <|
  seqE (.builtin (.assertEq (assertion "codec.write_u32_le: recompose"))
    [pack4F (vE "h0") (vE "h1") (vE "h2") (vE "h3"), vE "w"]) <|
  consVarsE byteTy ["u0", "u1", "u2", "u3"] (vE "tail")

/-- `IxCodec::write_tag_wide48(fshift: Field, h: Field, v: Field, tail: Bytes::Stream) -> Bytes::Stream`.
Serializes TagN rungs 4 (`R4 ≤ v < R5`, 5 bytes) and 5 (`R5 ≤ v < 2^56`, 9 bytes). -/
def codecWriteTagWide48Body (byteTy : Lower.Ty) : Expr :=
  let r4E : Expr := addE (addE (addE (mulE (litE 2) (vE "h")) (mulE (litE 256) (vE "h")))
    (litE 65536)) (litE 16777216)
  let r5E : Expr := addE r4E (litE 4294967296)
  let hdr4 : Expr := callE "UInt8::from_field"
    [addE (addE (vE "fshift") (mulE (litE 3) (vE "h"))) (litE 2)]
  let hdr5 : Expr := callE "UInt8::from_field"
    [addE (addE (vE "fshift") (mulE (litE 3) (vE "h"))) (litE 3)]
  decompose56E (subE (vE "v") r4E)
    "codec.write_tag_wide48: r4 hi" "codec.write_tag_wide48: r4 rec" <|
  matchE (sumExprs [vE "h4", vE "h5", vE "h6"])
    [(.literal 0, listConsE byteTy hdr4 (consVarsE byteTy ["u0", "u1", "u2", "u3"] (vE "tail"))),
     (.wildcard,
      decompose56E (subE (vE "v") r5E)
        "codec.write_tag_wide48: r5 hi" "codec.write_tag_wide48: r5 rec" <|
      listConsE byteTy hdr5
        (consVarsE byteTy ["u0", "u1", "u2", "u3", "u4", "u5", "u6", "u7"] (vE "tail")))]

/-- `IxCodec::write_tag_wide(fshift: Field, h: Field, v: Field, tail: Bytes::Stream) -> Bytes::Stream`.
Serializes TagN rungs 2 (`R2 ≤ v < R3`, 3 bytes), 3 (`R3 ≤ v < R4`, 4 bytes), or delegates
to `write_tag_wide48`. -/
def codecWriteTagWideBody (qual : String → String) (byteTy : Lower.Ty) : Expr :=
  let r2E : Expr := addE (mulE (litE 2) (vE "h")) (mulE (litE 256) (vE "h"))
  let r3E : Expr := addE r2E (litE 65536)
  let hdr2 : Expr := callE "UInt8::from_field" [addE (vE "fshift") (mulE (litE 3) (vE "h"))]
  let hdr3 : Expr := callE "UInt8::from_field"
    [addE (addE (vE "fshift") (mulE (litE 3) (vE "h"))) (litE 1)]
  decompose56E (subE (vE "v") r2E)
    "codec.write_tag_wide: r2 hi" "codec.write_tag_wide: r2 rec" <|
  matchE (sumExprs [vE "h2", vE "h3", vE "h4", vE "h5", vE "h6"])
    [(.literal 0, listConsE byteTy hdr2 (consVarsE byteTy ["u0", "u1"] (vE "tail"))),
     (.wildcard,
      decompose56E (subE (vE "v") r3E)
        "codec.write_tag_wide: r3 hi" "codec.write_tag_wide: r3 rec" <|
      matchE (sumExprs [vE "h3", vE "h4", vE "h5", vE "h6"])
        [(.literal 0, listConsE byteTy hdr3 (consVarsE byteTy ["u0", "u1", "u2"] (vE "tail"))),
         (.wildcard, callE (qual "write_tag_wide48") [vE "fshift", vE "h", vE "v", vE "tail"])])]

/-- `IxCodec::write_tag_tail(fshift: Field, h: Field, v: Field, tail: Bytes::Stream) -> Bytes::Stream`.
Serializes TagN rung 1 (`R1 ≤ v < R2`, 2 bytes) or delegates to `write_tag_wide`. -/
def codecWriteTagTailBody (qual : String → String) (byteTy : Lower.Ty) : Expr :=
  let r1E : Expr := mulE (litE 2) (vE "h")
  decompose56E (subE (vE "v") r1E)
    "codec.write_tag_tail: r1 hi" "codec.write_tag_tail: r1 rec" <|
  matchE (sumExprs [vE "h2", vE "h3", vE "h4", vE "h5", vE "h6"])
    [(.literal 0,
      matchE (callE "UInt8::raw_lt" [vE "h1", vE "h"])
        [(.literal 1,
          let hdr1 := callE "UInt8::from_field" [addE (addE (vE "fshift") r1E) (vE "h1")]
          listConsE byteTy hdr1 (listConsE byteTy (vE "u0") (vE "tail"))),
         (.wildcard, callE (qual "write_tag_wide") [vE "fshift", vE "h", vE "v", vE "tail"])]),
     (.wildcard, callE (qual "write_tag_wide") [vE "fshift", vE "h", vE "v", vE "tail"])]

/-- `IxCodec::write_tag0(v: Field, tail: Bytes::Stream) -> Bytes::Stream`.
Fast-path `v < 128` in 1 row (`W1 ≈ 24`); full `[0, 2^56)` range via `write_tag_tail`. -/
def codecWriteTag0Body (qual : String → String) (byteTy : Lower.Ty) : Expr :=
  decompose56E (vE "v") "codec.write_tag0: hi" "codec.write_tag0: rec" <|
  matchE (sumExprs [vE "h1", vE "h2", vE "h3", vE "h4", vE "h5", vE "h6"])
    [(.literal 0,
      matchE (callE "UInt8::raw_lt" [vE "h0", litE 128])
        [(.literal 1, listConsE byteTy (vE "u0") (vE "tail")),
         (.wildcard, callE (qual "write_tag_tail") [litE 0, litE 64, vE "v", vE "tail"])]),
     (.wildcard, callE (qual "write_tag_tail") [litE 0, litE 64, vE "v", vE "tail"])]

/-- `IxCodec::write_tag4(flag: Field, v: Field, tail: Bytes::Stream) -> Bytes::Stream`.
Fast-path `v < 8` in 1 row (`W1 ≈ 26`); enforces `flag < 16` and full `[0, 2^56)` range. -/
def codecWriteTag4Body (qual : String → String) (byteTy : Lower.Ty) : Expr :=
  seqE (.builtin (.assertEq (assertion "codec.write_tag4: flag < 16"))
    [callE "UInt8::raw_lt" [vE "flag", litE 16], litE 1]) <|
  letE "fshift" (mulE (litE 16) (vE "flag")) <|
  decompose56E (vE "v") "codec.write_tag4: hi" "codec.write_tag4: rec" <|
  matchE (sumExprs [vE "h1", vE "h2", vE "h3", vE "h4", vE "h5", vE "h6"])
    [(.literal 0,
      matchE (callE "UInt8::raw_lt" [vE "h0", litE 8])
        [(.literal 1,
          listConsE byteTy (callE "UInt8::from_field" [addE (vE "fshift") (vE "h0")]) (vE "tail")),
         (.wildcard, callE (qual "write_tag_tail") [vE "fshift", litE 4, vE "v", vE "tail"])]),
     (.wildcard, callE (qual "write_tag_tail") [vE "fshift", litE 4, vE "v", vE "tail"])]

/-- `IxCodec::split_56_8_to_32_32(lo56: Field, hi8: Field) -> (Field, Field)`.
1-row checked conversion from `(lo56, hi8)` (`lo56 < 2^56, hi8 < 256`) to `(lo32, hi32)`. -/
def codecSplit568To3232Body : Expr :=
  .letValue (.array [.bind "h0", .bind "h1", .bind "h2", .bind "h3",
                     .bind "h4", .bind "h5", .bind "h6", .bind "h7"])
    (.hint (.array .field 8) (vE "lo56") "bytes_le") <|
  .letValue (.tuple [.bind "u0", .bind "u1"]) (callE "UInt8::from_fields" [vE "h0", vE "h1"]) <|
  .letValue (.tuple [.bind "u2", .bind "u3"]) (callE "UInt8::from_fields" [vE "h2", vE "h3"]) <|
  .letValue (.tuple [.bind "u4", .bind "u5"]) (callE "UInt8::from_fields" [vE "h4", vE "h5"]) <|
  .letValue (.tuple [.bind "u6", .bind "u7"]) (callE "UInt8::from_fields" [vE "h6", vE "hi8"]) <|
  seqE (.builtin (.assertEq (assertion "codec.split_56_8: recompose"))
    [pack7F (vE "h0") (vE "h1") (vE "h2") (vE "h3") (vE "h4") (vE "h5") (vE "h6"), vE "lo56"]) <|
  .tuple [pack4F (vE "h0") (vE "h1") (vE "h2") (vE "h3"),
          pack4F (vE "h4") (vE "h5") (vE "h6") (vE "hi8")]

/-- All 17 functions of the standalone `IxCodec` Formal Aiur module (7 helpers + 10 public chips). -/
def codecPrimFunctions : List Fn :=
  [ { name := "read_u64_le", params := [("n", .field), ("s", byteStreamTy)],
      result := .tuple [.field, .field, .field, byteStreamTy], isInline := false,
      body := codecReadU64LeBody u8Ty }
  , { name := "read_tag_u64_add", params := [("h", .field), ("s", byteStreamTy)],
      result := .tuple [.field, .field, .field, byteStreamTy], isInline := false,
      body := codecReadTagU64AddBody u8Ty }
  , { name := "read_tag_wide", params := [("c", .field), ("h", .field), ("s", byteStreamTy)],
      result := .tuple [.field, .field, .field, byteStreamTy], isInline := false,
      body := codecReadTagWideBody id }
  , { name := "read_tag_tail", params := [("q", .field), ("h", .field), ("s", byteStreamTy)],
      result := .tuple [.field, .field, .field, byteStreamTy], isInline := false,
      body := codecReadTagTailBody id u8Ty }
  , { name := "read_tag0", params := [("s", byteStreamTy)],
      result := .tuple [.field, .field, .field, byteStreamTy], isInline := false,
      body := codecReadTag0Body id u8Ty }
  , { name := "read_tag2", params := [("s", byteStreamTy)],
      result := .tuple [.field, .field, .field, .field, byteStreamTy], isInline := false,
      body := codecReadTag2Body id u8Ty }
  , { name := "read_tag4", params := [("s", byteStreamTy)],
      result := .tuple [.field, .field, .field, .field, byteStreamTy], isInline := false,
      body := codecReadTag4Body id u8Ty }
  , { name := "read_addr32", params := [("s", byteStreamTy)],
      result := .tuple [.field, .array .field 8, byteStreamTy], isInline := false,
      body := codecReadAddr32Body u8Ty }
  , { name := "read_bytes_slice", params := [("n", .field), ("s", byteStreamTy)],
      result := .tuple [.field, byteStreamTy, byteStreamTy], isInline := false,
      body := codecReadBytesSliceBody id u8Ty }
  , { name := "skip_bytes_n", params := [("n", .field), ("s", byteStreamTy)],
      result := .tuple [.field, byteStreamTy], isInline := false,
      body := codecSkipBytesNBody id u8Ty }
  , { name := "write_u32_le", params := [("w", .field), ("tail", byteStreamTy)],
      result := byteStreamTy, isInline := false,
      body := codecWriteU32LeBody u8Ty }
  , { name := "write_tag_wide48",
      params := [("fshift", .field), ("h", .field), ("v", .field), ("tail", byteStreamTy)],
      result := byteStreamTy, isInline := false,
      body := codecWriteTagWide48Body u8Ty }
  , { name := "write_tag_wide",
      params := [("fshift", .field), ("h", .field), ("v", .field), ("tail", byteStreamTy)],
      result := byteStreamTy, isInline := false,
      body := codecWriteTagWideBody id u8Ty }
  , { name := "write_tag_tail",
      params := [("fshift", .field), ("h", .field), ("v", .field), ("tail", byteStreamTy)],
      result := byteStreamTy, isInline := false,
      body := codecWriteTagTailBody id u8Ty }
  , { name := "write_tag0", params := [("v", .field), ("tail", byteStreamTy)],
      result := byteStreamTy, isInline := false,
      body := codecWriteTag0Body id u8Ty }
  , { name := "write_tag4", params := [("flag", .field), ("v", .field), ("tail", byteStreamTy)],
      result := byteStreamTy, isInline := false,
      body := codecWriteTag4Body id u8Ty }
  , { name := "split_56_8_to_32_32", params := [("lo56", .field), ("hi8", .field)],
      result := .tuple [.field, .field], isInline := false,
      body := codecSplit568To3232Body }
  ]

/-- Standalone Formal Aiur module `IxCodec` exporting all 17 verified codec chips. -/
def codecPrimModule : Aiur.Modules.Program Nat :=
  { modules := [{
      name := "IxCodec"
      body := .definitions { program := { functions := codecPrimFunctions } }
    }] }

private theorem isPlainExpr_popOneE (byteTy : Lower.Ty) (cur : Expr) (bVar rVar : String)
    (failExpr contExpr : Expr)
    (hcur : isPlainExpr cur = true) (hf : isPlainExpr failExpr = true)
    (hc : isPlainExpr contExpr = true) :
    isPlainExpr (popOneE byteTy cur bVar rVar failExpr contExpr) = true := by
  simp [popOneE, matchE, isPlainExpr, isPlainArms, hcur, hf, hc]

private theorem isPlainExpr_popBytesE (byteTy : Lower.Ty) (failExpr : Expr)
    (hf : isPlainExpr failExpr = true) :
    ∀ (vars : List String) (cur : Expr) (restVar : String) (cont : Expr),
      isPlainExpr cur = true → isPlainExpr cont = true →
      isPlainExpr (popBytesE byteTy failExpr vars cur restVar cont) = true
  | [], cur, restVar, cont, hcur, hc => by
    simp [popBytesE, letE, isPlainExpr, hcur, hc]
  | [bVar], cur, restVar, cont, hcur, hc =>
    isPlainExpr_popOneE byteTy cur bVar restVar failExpr cont hcur hf hc
  | bVar :: b2 :: more, cur, restVar, cont, hcur, hc =>
    isPlainExpr_popOneE byteTy cur bVar (bVar ++ "_r") failExpr _ hcur hf
      (isPlainExpr_popBytesE byteTy failExpr hf (b2 :: more) (vE (bVar ++ "_r")) restVar cont
        (by simp [vE, isPlainExpr]) hc)

private theorem isPlainExpr_codecReadTagU64AddCont :
    isPlainExpr codecReadTagU64AddCont = true := rfl

private theorem isPlainExpr_codecReadTagU64AddBody (byteTy : Lower.Ty) :
    isPlainExpr (codecReadTagU64AddBody byteTy) = true :=
  isPlainExpr_popBytesE byteTy _ rfl _ _ _ _ rfl isPlainExpr_codecReadTagU64AddCont

/-- Every function emitted in `codecPrimModule` is strictly plain (`Lower.isPlainExpr = true`). -/
theorem codecPrimFunctions_plain : ∀ f ∈ codecPrimFunctions, isPlainExpr f.body = true := by
  intro f hf
  simp only [codecPrimFunctions, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact isPlainExpr_codecReadTagU64AddBody _ | rfl

end CodecPrimBodies

/-! ## Section 3: Elaborated ASTs, World Hypotheses & Executable Checkers -/

section WorldAndChecker

variable {F : Type} [Field F] [DecidableEq F]

private def codecQual (nm : String) : String := "IxCodec::" ++ nm

private abbrev elabBody (e : Expr) : Aiur.Generic.Expr F :=
  e.map (Nat.cast : Nat → F)

private abbrev byteTyF : Lower.Ty := .field

/-- Expected elaborated `UInt8::to_field` body. -/
def u8ToFieldBody : Aiur.Generic.Expr F := .var "byte"

/-- Expected elaborated `UInt8::from_fields` body. -/
def u8FromFieldsBody : Aiur.Generic.Expr F :=
  .letValue .wildcard (.call "UInt8::range_pair" (some []) [.var "a", .var "b"])
    (.tuple [.var "a", .var "b"])

/-- Expected elaborated `UInt8::bit_decomposition` body. -/
def u8BitDecompBody : Aiur.Generic.Expr F :=
  .call "UInt8::raw_bit_decomposition" (some []) [.var "x"]

/-- Expected elaborated `UInt8::raw_lt` body. -/
def u8RawLtBody : Aiur.Generic.Expr F :=
  .letValue (.tuple [.wildcard, .bind "borrow"])
    (.call "UInt8::raw_sub" (some []) [.var "a", .var "b"])
    (.var "borrow")

/-- Expected elaborated `(name, params, body)` table for all 17 `IxCodec::*` functions (over `Nat`). -/
def expectedCodecPrimFnsNat : List (String × List String × Expr) :=
  [ ("IxCodec::read_u64_le", ["n", "s"], codecReadU64LeBody byteTyF)
  , ("IxCodec::read_tag_u64_add", ["h", "s"], codecReadTagU64AddBody byteTyF)
  , ("IxCodec::read_tag_wide", ["c", "h", "s"], codecReadTagWideBody codecQual)
  , ("IxCodec::read_tag_tail", ["q", "h", "s"], codecReadTagTailBody codecQual byteTyF)
  , ("IxCodec::read_tag0", ["s"], codecReadTag0Body codecQual byteTyF)
  , ("IxCodec::read_tag2", ["s"], codecReadTag2Body codecQual byteTyF)
  , ("IxCodec::read_tag4", ["s"], codecReadTag4Body codecQual byteTyF)
  , ("IxCodec::read_addr32", ["s"], codecReadAddr32Body byteTyF)
  , ("IxCodec::read_bytes_slice", ["n", "s"], codecReadBytesSliceBody codecQual byteTyF)
  , ("IxCodec::skip_bytes_n", ["n", "s"], codecSkipBytesNBody codecQual byteTyF)
  , ("IxCodec::write_u32_le", ["w", "tail"], codecWriteU32LeBody byteTyF)
  , ("IxCodec::write_tag_wide48", ["fshift", "h", "v", "tail"], codecWriteTagWide48Body byteTyF)
  , ("IxCodec::write_tag_wide", ["fshift", "h", "v", "tail"], codecWriteTagWideBody codecQual byteTyF)
  , ("IxCodec::write_tag_tail", ["fshift", "h", "v", "tail"], codecWriteTagTailBody codecQual byteTyF)
  , ("IxCodec::write_tag0", ["v", "tail"], codecWriteTag0Body codecQual byteTyF)
  , ("IxCodec::write_tag4", ["flag", "v", "tail"], codecWriteTag4Body codecQual byteTyF)
  , ("IxCodec::split_56_8_to_32_32", ["lo56", "hi8"], codecSplit568To3232Body)
  ]

/-- Expected elaborated `(name, params, body)` table for all 17 `IxCodec::*` functions (over `F`). -/
def expectedCodecPrimFns : List (String × List String × Aiur.Generic.Expr F) :=
  expectedCodecPrimFnsNat.map fun entry => (entry.1, entry.2.1, elabBody entry.2.2)

/-- Base `UInt8` operational contracts needed by `IxCodec` (zero new lookup tables!). -/
structure CodecPrimBaseContracts (world : World F) : Prop where
  u8_to_field : ∀ v h r h', EvalFn world "UInt8::to_field" [v] h r h' → r = v ∧ h' = h
  u8_from_field : ∀ v h r h', EvalFn world "UInt8::from_field" [v] h r h' →
    r = v ∧ h' = h ∧ ∃ b : Nat, b < 256 ∧ v = .field (b : F)
  u8_from_fields : ∀ va vb h r h', EvalFn world "UInt8::from_fields" [va, vb] h r h' →
    r = .tuple [va, vb] ∧ h' = h ∧
    ∃ a b : Nat, a < 256 ∧ b < 256 ∧ va = .field (a : F) ∧ vb = .field (b : F)
  u8_bit_decomposition : ∀ v h r h', EvalFn world "UInt8::bit_decomposition" [v] h r h' →
    h' = h ∧ ∃ b : Nat, b < 256 ∧ v = .field (b : F) ∧
      r = .tuple ((List.range 8).map fun i => .field (((b / 2 ^ i) % 2 : Nat) : F))
  u8_raw_add : ∀ va vb h r h', EvalFn world "UInt8::raw_add" [va, vb] h r h' →
    h' = h ∧ ∃ a b : Nat, a < 256 ∧ b < 256 ∧ va = .field (a : F) ∧ vb = .field (b : F) ∧
      r = .tuple [.field (((a + b) % 256 : Nat) : F), .field (((a + b) / 256 : Nat) : F)]
  u8_raw_lt : ∀ va vb h r h', EvalFn world "UInt8::raw_lt" [va, vb] h r h' →
    h' = h ∧ ∃ a b : Nat, a < 256 ∧ b < 256 ∧ va = .field (a : F) ∧ vb = .field (b : F) ∧
      r = .field ((if a < b then 1 else 0 : Nat) : F)

/-- Complete world hypothesis for `IxCodec`: base `UInt8` contracts plus all 17 functions. -/
structure CodecPrimWorld (world : World F) : Prop where
  base : CodecPrimBaseContracts world
  hasFn : ∀ entry ∈ expectedCodecPrimFns (F := F),
    WorldHasFn world entry.1 entry.2.1 entry.2.2

private def checkFnBody (s : Generic.Source F) (nm : String) (ps : List String)
    (body : Aiur.Generic.Expr F) : Bool :=
  match s.program.findFunction? nm with
  | some f => f.typeParams.isEmpty && (f.params.map Prod.fst == ps) && (f.body == body)
  | none => false

private def u8Pairs : List (Nat × Nat) :=
  (List.range 256).flatMap fun a => (List.range 256).map fun b => (a, b)

/-- Check the 5 existing `UInt8` static maps and 7 backing tables used by `IxCodec`. -/
def checkCodecPrimBaseTables (s : Generic.Source F) : Bool :=
  checkNoFunction s "UInt8::from_field" &&
  checkNoFunction s "UInt8::raw_bit_decomposition" &&
  checkNoFunction s "UInt8::range_pair" &&
  checkNoFunction s "UInt8::raw_add" &&
  checkNoFunction s "UInt8::raw_sub" &&
  checkMap s "UInt8::from_field" "UInt8::byte_inputs" "UInt8::byte_values" &&
  checkMap s "UInt8::raw_bit_decomposition" "UInt8::byte_inputs" "UInt8::byte_bits" &&
  checkMap s "UInt8::range_pair" "UInt8::pair_inputs" "UInt8::pair_units" &&
  checkMap s "UInt8::raw_add" "UInt8::pair_inputs" "UInt8::pair_adds" &&
  checkMap s "UInt8::raw_sub" "UInt8::pair_inputs" "UInt8::pair_subs" &&
  checkTable s "UInt8::byte_inputs"
    ((List.range 256).map fun (x : Nat) => .tuple [.field (x : F)]) &&
  checkTable s "UInt8::byte_values"
    ((List.range 256).map fun (x : Nat) => .field (x : F)) &&
  checkTable s "UInt8::byte_bits"
    ((List.range 256).map fun (x : Nat) =>
      .tuple ((List.range 8).map fun (i : Nat) => .field (((x / 2 ^ i) % 2 : Nat) : F))) &&
  checkTable s "UInt8::pair_inputs"
    (u8Pairs.map fun (a, b) => .tuple [.field (a : F), .field (b : F)]) &&
  checkTable s "UInt8::pair_units"
    (u8Pairs.map fun _ => .tuple []) &&
  checkTable s "UInt8::pair_adds"
    (u8Pairs.map fun (a, b) =>
      .tuple [.field (((a + b) % 256 : Nat) : F), .field (((a + b) / 256 : Nat) : F)]) &&
  checkTable s "UInt8::pair_subs"
    (u8Pairs.map fun (a, b) =>
      .tuple [.field (((a + 256 - b) % 256 : Nat) : F),
              .field ((if a < b then 1 else 0 : Nat) : F)])

/-- Check the 4 `UInt8` inline wrappers used by `IxCodec`. -/
def checkCodecPrimBaseFns (s : Generic.Source F) : Bool :=
  checkFnBody s "UInt8::to_field" ["byte"] u8ToFieldBody &&
  checkFnBody s "UInt8::from_fields" ["a", "b"] u8FromFieldsBody &&
  checkFnBody s "UInt8::bit_decomposition" ["x"] u8BitDecompBody &&
  checkFnBody s "UInt8::raw_lt" ["a", "b"] u8RawLtBody

/-- Check all 17 elaborated `IxCodec::*` functions in `s`. -/
def checkCodecPrimFunctions (s : Generic.Source F) : Bool :=
  (expectedCodecPrimFns (F := F)).all fun entry =>
    decide (entry.1.toList.head? ≠ some '$') &&
    checkFnBody s entry.1 entry.2.1 entry.2.2

/-- Complete computable world check for `IxCodec`. -/
def checkCodecPrimWorld (s : Generic.Source F) : Bool :=
  checkCodecPrimBaseTables s && checkCodecPrimBaseFns s && checkCodecPrimFunctions s


end WorldAndChecker

theorem hasDoubleColon_ixCodec (suffix : String) :
    Lower.hasDoubleColon ("IxCodec::" ++ suffix).toList = true := by
  rw [String.toList_append]
  change Lower.hasDoubleColon ('I' :: 'x' :: 'C' :: 'o' :: 'd' :: 'e' :: 'c' :: ':' :: ':' :: suffix.toList) = true
  simp [Lower.hasDoubleColon]

theorem qualifyName_ixCodec (suffix : String) :
    Lower.qualifyName ("IxCodec::" ++ suffix) = "IxCodec::" ++ suffix := by
  unfold Lower.qualifyName
  rw [hasDoubleColon_ixCodec]
  rfl

end IxCC.AiurBackend.CodecPrimSpec
