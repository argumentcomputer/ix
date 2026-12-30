import IxCCAiur.Blake3Core
import Aiur.Library.Blake2b512
import Cryptix.CertiBlake2b

/-! # Core ASTs, World Checker & Contract Signatures for `Aiur.Library.Blake2b512` (`IxCCAiur.Blake2bCore`) -/

set_option autoImplicit false

namespace IxCC.AiurBackend.Blake2bSpec

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open Cryptix.CertiBlake2b (Digest64 Block State compress)
open IxCC.AiurBackend.Gadgets (WorldHasFn)
open IxCC.AiurBackend.World (worldHasFn_of_check)
open IxCC.AiurBackend.Blake3Spec
  (u64v Blake3LibraryWorld checkBlake3World blake3LibraryWorld_of_check)

/-- Canonical `SourceValue F` representation of `Blake2b512::Digest64 = [U64; 8]`. -/
def digest64V {F : Type} [Field F] (d : Digest64) : SourceValue F :=
  .tuple [u64v d.w0, u64v d.w1, u64v d.w2, u64v d.w3,
          u64v d.w4, u64v d.w5, u64v d.w6, u64v d.w7]

/-- Canonical `SourceValue F` representation of `Blake2b512::Block128 = [U64; 16]`. -/
def block128V {F : Type} [Field F] (m : Block) : SourceValue F :=
  .tuple [u64v m.m0, u64v m.m1, u64v m.m2, u64v m.m3,
          u64v m.m4, u64v m.m5, u64v m.m6, u64v m.m7,
          u64v m.m8, u64v m.m9, u64v m.m10, u64v m.m11,
          u64v m.m12, u64v m.m13, u64v m.m14, u64v m.m15]

/-- Canonical `SourceValue F` representation of 16-word `BLAKE2b` working state `[U64; 16]`. -/
def state16V {F : Type} [Field F] (s : State) : SourceValue F :=
  .tuple [u64v s.v0, u64v s.v1, u64v s.v2, u64v s.v3,
          u64v s.v4, u64v s.v5, u64v s.v6, u64v s.v7,
          u64v s.v8, u64v s.v9, u64v s.v10, u64v s.v11,
          u64v s.v12, u64v s.v13, u64v s.v14, u64v s.v15]


/-! ## Section 2: Expected Elaborated ASTs for `Aiur.Library.Blake2b512` & Computable World Checker -/

section WorldDefs

variable {F : Type} [Field F] [DecidableEq F]

/-- All `UInt8::BYTE_N` indices referenced by `Blake2b512::iv`, `UInt64::ZERO`, and `UInt64::MAX`. -/
def blake2bByteNums : List Nat :=
  [0, 255,
   8, 201, 188, 243, 103, 230, 9, 106,
   59, 167, 202, 132, 133, 174, 187,
   43, 248, 148, 254, 114, 110, 60,
   241, 54, 29, 95, 58, 245, 79, 165,
   209, 130, 173, 127, 82, 14, 81,
   31, 108, 62, 140, 104, 5, 155,
   107, 189, 65, 251, 171, 217, 131,
   121, 33, 126, 19, 25, 205, 224, 91]

/-- The 8 little-endian byte octuples of RFC 7693 `BLAKE2b` `IV[0..7]`. -/
def blake2bIvWordBytes : List (List Nat) :=
  [ [8, 201, 188, 243, 103, 230, 9, 106]
  , [59, 167, 202, 132, 133, 174, 103, 187]
  , [43, 248, 148, 254, 114, 243, 110, 60]
  , [241, 54, 29, 95, 58, 245, 79, 165]
  , [209, 130, 230, 173, 127, 82, 14, 81]
  , [31, 108, 62, 43, 140, 104, 5, 155]
  , [107, 189, 65, 251, 171, 217, 131, 31]
  , [121, 33, 126, 19, 25, 205, 224, 91] ]

private abbrev gByte (n : Nat) : Aiur.Generic.Expr F :=
  .global s!"UInt8::BYTE_{n}" (some .field)

private abbrev u8f (e : Aiur.Generic.Expr F) : Aiur.Generic.Expr F :=
  .call "UInt8::to_field" (some []) [e]

private def b2Lo32Body : Aiur.Generic.Expr F :=
  .binary .add
    (.binary .add
      (.binary .add (u8f (.index (.var "w") 0))
        (.binary .mul (.literal (256 : F)) (u8f (.index (.var "w") 1))))
      (.binary .mul (.literal (65536 : F)) (u8f (.index (.var "w") 2))))
    (.binary .mul (.literal (16777216 : F)) (u8f (.index (.var "w") 3)))

private def b2Hi32Body : Aiur.Generic.Expr F :=
  .binary .add
    (.binary .add
      (.binary .add (u8f (.index (.var "w") 4))
        (.binary .mul (.literal (256 : F)) (u8f (.index (.var "w") 5))))
      (.binary .mul (.literal (65536 : F)) (u8f (.index (.var "w") 6))))
    (.binary .mul (.literal (16777216 : F)) (u8f (.index (.var "w") 7)))

private def b2U64XorBody : Aiur.Generic.Expr F :=
  .array ((List.range 8).map fun i =>
    .call "UInt8::xor" (some []) [.index (.var "a") i, .index (.var "b") i])

private def u64WordFieldsExpr (v : String) : Aiur.Generic.Expr F :=
  .array ((List.range 8).map fun i => u8f (.index (.var v) i))

private def b2Add3XorRotrBody (xName msgLo msgHi : String) (o0 o1 o2 o3 o4 o5 o6 o7 : String) :
    Aiur.Generic.Expr F :=
  .letValue (.bind "raw")
    (.hint (.array .field 8)
      (.tuple [u64WordFieldsExpr "a", u64WordFieldsExpr "b", u64WordFieldsExpr xName]) "u64.add3") <|
  .letValue (.tuple [.bind "x0", .bind "r0"])
    (.call "UInt8::xor_check_right" (some []) [.index (.var "d") 0, .index (.var "raw") 0]) <|
  .letValue (.tuple [.bind "x1", .bind "r1"])
    (.call "UInt8::xor_check_right" (some []) [.index (.var "d") 1, .index (.var "raw") 1]) <|
  .letValue (.tuple [.bind "x2", .bind "r2"])
    (.call "UInt8::xor_check_right" (some []) [.index (.var "d") 2, .index (.var "raw") 2]) <|
  .letValue (.tuple [.bind "x3", .bind "r3"])
    (.call "UInt8::xor_check_right" (some []) [.index (.var "d") 3, .index (.var "raw") 3]) <|
  .letValue (.tuple [.bind "x4", .bind "r4"])
    (.call "UInt8::xor_check_right" (some []) [.index (.var "d") 4, .index (.var "raw") 4]) <|
  .letValue (.tuple [.bind "x5", .bind "r5"])
    (.call "UInt8::xor_check_right" (some []) [.index (.var "d") 5, .index (.var "raw") 5]) <|
  .letValue (.tuple [.bind "x6", .bind "r6"])
    (.call "UInt8::xor_check_right" (some []) [.index (.var "d") 6, .index (.var "raw") 6]) <|
  .letValue (.tuple [.bind "x7", .bind "r7"])
    (.call "UInt8::xor_check_right" (some []) [.index (.var "d") 7, .index (.var "raw") 7]) <|
  .letValue (.bind "res")
    (.array [.var "r0", .var "r1", .var "r2", .var "r3", .var "r4", .var "r5", .var "r6", .var "r7"]) <|
  .letValue (.bind "c_lo")
    (.binary .div
      (.binary .sub
        (.binary .add
          (.binary .add (.call "Blake2b512::lo32" (some []) [.var "a"])
                        (.call "Blake2b512::lo32" (some []) [.var "b"]))
          (.call "Blake2b512::lo32" (some []) [.var xName]))
        (.call "Blake2b512::lo32" (some []) [.var "res"]))
      (.literal (4294967296 : F))) <|
  .letValue .wildcard
    (.builtin (.assertEq { message := some msgLo, runtimeCheck := false })
      [.binary .mul
         (.binary .mul (.var "c_lo") (.binary .sub (.var "c_lo") (.literal (1 : F))))
         (.binary .sub (.var "c_lo") (.literal (2 : F))),
       .literal (0 : F)]) <|
  .letValue (.bind "c_hi")
    (.binary .div
      (.binary .sub
        (.binary .add
          (.binary .add
            (.binary .add (.call "Blake2b512::hi32" (some []) [.var "a"])
                          (.call "Blake2b512::hi32" (some []) [.var "b"]))
            (.call "Blake2b512::hi32" (some []) [.var xName]))
          (.var "c_lo"))
        (.call "Blake2b512::hi32" (some []) [.var "res"]))
      (.literal (4294967296 : F))) <|
  .letValue .wildcard
    (.builtin (.assertEq { message := some msgHi, runtimeCheck := false })
      [.binary .mul
         (.binary .mul (.var "c_hi") (.binary .sub (.var "c_hi") (.literal (1 : F))))
         (.binary .sub (.var "c_hi") (.literal (2 : F))),
       .literal (0 : F)]) <|
  .tuple [.var "res",
    .array [.var o0, .var o1, .var o2, .var o3, .var o4, .var o5, .var o6, .var o7]]

private def b2Add3XorRotr32Body : Aiur.Generic.Expr F :=
  b2Add3XorRotrBody "x" "blake2b add3 c_lo" "blake2b add3 c_hi"
    "x4" "x5" "x6" "x7" "x0" "x1" "x2" "x3"

private def b2Add3XorRotr16Body : Aiur.Generic.Expr F :=
  b2Add3XorRotrBody "y" "blake2b add3b c_lo" "blake2b add3b c_hi"
    "x2" "x3" "x4" "x5" "x6" "x7" "x0" "x1"

private def b2Add2XorRotr24Body : Aiur.Generic.Expr F :=
  .letValue (.bind "raw")
    (.hint (.array .field 8)
      (.tuple [u64WordFieldsExpr "c", u64WordFieldsExpr "d"]) "u64.add2") <|
  .letValue (.tuple [.bind "x0", .bind "r0"])
    (.call "UInt8::xor_check_right" (some []) [.index (.var "b") 0, .index (.var "raw") 0]) <|
  .letValue (.tuple [.bind "x1", .bind "r1"])
    (.call "UInt8::xor_check_right" (some []) [.index (.var "b") 1, .index (.var "raw") 1]) <|
  .letValue (.tuple [.bind "x2", .bind "r2"])
    (.call "UInt8::xor_check_right" (some []) [.index (.var "b") 2, .index (.var "raw") 2]) <|
  .letValue (.tuple [.bind "x3", .bind "r3"])
    (.call "UInt8::xor_check_right" (some []) [.index (.var "b") 3, .index (.var "raw") 3]) <|
  .letValue (.tuple [.bind "x4", .bind "r4"])
    (.call "UInt8::xor_check_right" (some []) [.index (.var "b") 4, .index (.var "raw") 4]) <|
  .letValue (.tuple [.bind "x5", .bind "r5"])
    (.call "UInt8::xor_check_right" (some []) [.index (.var "b") 5, .index (.var "raw") 5]) <|
  .letValue (.tuple [.bind "x6", .bind "r6"])
    (.call "UInt8::xor_check_right" (some []) [.index (.var "b") 6, .index (.var "raw") 6]) <|
  .letValue (.tuple [.bind "x7", .bind "r7"])
    (.call "UInt8::xor_check_right" (some []) [.index (.var "b") 7, .index (.var "raw") 7]) <|
  .letValue (.bind "res")
    (.array [.var "r0", .var "r1", .var "r2", .var "r3", .var "r4", .var "r5", .var "r6", .var "r7"]) <|
  .letValue (.bind "c_lo")
    (.binary .div
      (.binary .sub
        (.binary .add (.call "Blake2b512::lo32" (some []) [.var "c"])
                      (.call "Blake2b512::lo32" (some []) [.var "d"]))
        (.call "Blake2b512::lo32" (some []) [.var "res"]))
      (.literal (4294967296 : F))) <|
  .letValue .wildcard
    (.builtin (.assertEq { message := some "blake2b add2 c_lo", runtimeCheck := false })
      [.binary .mul (.var "c_lo") (.binary .sub (.var "c_lo") (.literal (1 : F))),
       .literal (0 : F)]) <|
  .letValue (.bind "c_hi")
    (.binary .div
      (.binary .sub
        (.binary .add
          (.binary .add (.call "Blake2b512::hi32" (some []) [.var "c"])
                        (.call "Blake2b512::hi32" (some []) [.var "d"]))
          (.var "c_lo"))
        (.call "Blake2b512::hi32" (some []) [.var "res"]))
      (.literal (4294967296 : F))) <|
  .letValue .wildcard
    (.builtin (.assertEq { message := some "blake2b add2 c_hi", runtimeCheck := false })
      [.binary .mul (.var "c_hi") (.binary .sub (.var "c_hi") (.literal (1 : F))),
       .literal (0 : F)]) <|
  .tuple [.var "res",
    .array [.var "x3", .var "x4", .var "x5", .var "x6", .var "x7", .var "x0", .var "x1", .var "x2"]]

private def b2Add2XorRotr63Body : Aiur.Generic.Expr F :=
  .letValue (.bind "raw")
    (.hint (.array .field 8)
      (.tuple [u64WordFieldsExpr "c", u64WordFieldsExpr "d"]) "u64.add2") <|
  .letValue (.tuple [.bind "p0", .bind "r0"])
    (.call "UInt8::xor_split7_check_right" (some []) [.index (.var "b") 0, .index (.var "raw") 0]) <|
  .letValue (.tuple [.bind "p1", .bind "r1"])
    (.call "UInt8::xor_split7_check_right" (some []) [.index (.var "b") 1, .index (.var "raw") 1]) <|
  .letValue (.tuple [.bind "p2", .bind "r2"])
    (.call "UInt8::xor_split7_check_right" (some []) [.index (.var "b") 2, .index (.var "raw") 2]) <|
  .letValue (.tuple [.bind "p3", .bind "r3"])
    (.call "UInt8::xor_split7_check_right" (some []) [.index (.var "b") 3, .index (.var "raw") 3]) <|
  .letValue (.tuple [.bind "p4", .bind "r4"])
    (.call "UInt8::xor_split7_check_right" (some []) [.index (.var "b") 4, .index (.var "raw") 4]) <|
  .letValue (.tuple [.bind "p5", .bind "r5"])
    (.call "UInt8::xor_split7_check_right" (some []) [.index (.var "b") 5, .index (.var "raw") 5]) <|
  .letValue (.tuple [.bind "p6", .bind "r6"])
    (.call "UInt8::xor_split7_check_right" (some []) [.index (.var "b") 6, .index (.var "raw") 6]) <|
  .letValue (.tuple [.bind "p7", .bind "r7"])
    (.call "UInt8::xor_split7_check_right" (some []) [.index (.var "b") 7, .index (.var "raw") 7]) <|
  .letValue (.bind "res")
    (.array [.var "r0", .var "r1", .var "r2", .var "r3", .var "r4", .var "r5", .var "r6", .var "r7"]) <|
  .letValue (.bind "c_lo")
    (.binary .div
      (.binary .sub
        (.binary .add (.call "Blake2b512::lo32" (some []) [.var "c"])
                      (.call "Blake2b512::lo32" (some []) [.var "d"]))
        (.call "Blake2b512::lo32" (some []) [.var "res"]))
      (.literal (4294967296 : F))) <|
  .letValue .wildcard
    (.builtin (.assertEq { message := some "blake2b add2b c_lo", runtimeCheck := false })
      [.binary .mul (.var "c_lo") (.binary .sub (.var "c_lo") (.literal (1 : F))),
       .literal (0 : F)]) <|
  .letValue (.bind "c_hi")
    (.binary .div
      (.binary .sub
        (.binary .add
          (.binary .add (.call "Blake2b512::hi32" (some []) [.var "c"])
                        (.call "Blake2b512::hi32" (some []) [.var "d"]))
          (.var "c_lo"))
        (.call "Blake2b512::hi32" (some []) [.var "res"]))
      (.literal (4294967296 : F))) <|
  .letValue .wildcard
    (.builtin (.assertEq { message := some "blake2b add2b c_hi", runtimeCheck := false })
      [.binary .mul (.var "c_hi") (.binary .sub (.var "c_hi") (.literal (1 : F))),
       .literal (0 : F)]) <|
  .letValue (.bind "rot")
    (.array
      [.call "UInt8::join7" (some []) [.var "p7", .var "p0"],
       .call "UInt8::join7" (some []) [.var "p0", .var "p1"],
       .call "UInt8::join7" (some []) [.var "p1", .var "p2"],
       .call "UInt8::join7" (some []) [.var "p2", .var "p3"],
       .call "UInt8::join7" (some []) [.var "p3", .var "p4"],
       .call "UInt8::join7" (some []) [.var "p4", .var "p5"],
       .call "UInt8::join7" (some []) [.var "p5", .var "p6"],
       .call "UInt8::join7" (some []) [.var "p6", .var "p7"]]) <|
  .tuple [.var "res", .var "rot"]

private def b2GFnBody : Aiur.Generic.Expr F :=
  .letValue (.tuple [.bind "a", .bind "d"])
    (.call "Blake2b512::add3_xor_rotr32" (some []) [.var "a", .var "b", .var "x", .var "d"]) <|
  .letValue (.tuple [.bind "c", .bind "b"])
    (.call "Blake2b512::add2_xor_rotr24" (some []) [.var "c", .var "d", .var "b"]) <|
  .letValue (.tuple [.bind "a", .bind "d"])
    (.call "Blake2b512::add3_xor_rotr16" (some []) [.var "a", .var "b", .var "y", .var "d"]) <|
  .letValue (.tuple [.bind "c", .bind "b"])
    (.call "Blake2b512::add2_xor_rotr63" (some []) [.var "c", .var "d", .var "b"]) <|
  .array [.var "a", .var "b", .var "c", .var "d"]

private def b2RoundBody : Aiur.Generic.Expr F :=
  .letValue (.array [.bind "v0", .bind "v4", .bind "v8", .bind "v12"])
    (.call "Blake2b512::g_fn" (some [])
      [.index (.var "v") 0, .index (.var "v") 4, .index (.var "v") 8, .index (.var "v") 12,
       .index (.var "m") 0, .index (.var "m") 1]) <|
  .letValue (.array [.bind "v1", .bind "v5", .bind "v9", .bind "v13"])
    (.call "Blake2b512::g_fn" (some [])
      [.index (.var "v") 1, .index (.var "v") 5, .index (.var "v") 9, .index (.var "v") 13,
       .index (.var "m") 2, .index (.var "m") 3]) <|
  .letValue (.array [.bind "v2", .bind "v6", .bind "v10", .bind "v14"])
    (.call "Blake2b512::g_fn" (some [])
      [.index (.var "v") 2, .index (.var "v") 6, .index (.var "v") 10, .index (.var "v") 14,
       .index (.var "m") 4, .index (.var "m") 5]) <|
  .letValue (.array [.bind "v3", .bind "v7", .bind "v11", .bind "v15"])
    (.call "Blake2b512::g_fn" (some [])
      [.index (.var "v") 3, .index (.var "v") 7, .index (.var "v") 11, .index (.var "v") 15,
       .index (.var "m") 6, .index (.var "m") 7]) <|
  .letValue (.array [.bind "v0", .bind "v5", .bind "v10", .bind "v15"])
    (.call "Blake2b512::g_fn" (some [])
      [.var "v0", .var "v5", .var "v10", .var "v15", .index (.var "m") 8, .index (.var "m") 9]) <|
  .letValue (.array [.bind "v1", .bind "v6", .bind "v11", .bind "v12"])
    (.call "Blake2b512::g_fn" (some [])
      [.var "v1", .var "v6", .var "v11", .var "v12", .index (.var "m") 10, .index (.var "m") 11]) <|
  .letValue (.array [.bind "v2", .bind "v7", .bind "v8", .bind "v13"])
    (.call "Blake2b512::g_fn" (some [])
      [.var "v2", .var "v7", .var "v8", .var "v13", .index (.var "m") 12, .index (.var "m") 13]) <|
  .letValue (.array [.bind "v3", .bind "v4", .bind "v9", .bind "v14"])
    (.call "Blake2b512::g_fn" (some [])
      [.var "v3", .var "v4", .var "v9", .var "v14", .index (.var "m") 14, .index (.var "m") 15]) <|
  .array [.var "v0", .var "v1", .var "v2", .var "v3",
          .var "v4", .var "v5", .var "v6", .var "v7",
          .var "v8", .var "v9", .var "v10", .var "v11",
          .var "v12", .var "v13", .var "v14", .var "v15"]

private def b2IvBody : Aiur.Generic.Expr F :=
  .array (blake2bIvWordBytes.map fun bs => .array (bs.map gByte))

private def b2PermM (idxs : List Nat) : Aiur.Generic.Expr F :=
  .array (idxs.map fun i => .index (.var "m") i)

private def b2CompressBody : Aiur.Generic.Expr F :=
  .letValue (.bind "iv_w") (.call "Blake2b512::iv" (some []) []) <|
  .letValue (.bind "v12")
    (.call "Blake2b512::u64_xor" (some []) [.index (.var "iv_w") 4, .var "t_lo"]) <|
  .letValue (.bind "v13")
    (.call "Blake2b512::u64_xor" (some []) [.index (.var "iv_w") 5, .var "t_hi"]) <|
  .letValue (.bind "f0")
    (.matchValue (.var "is_last")
      [ (.literal (0 : F), .global "UInt64::ZERO" (some (.array .field 8)))
      , (.wildcard, .global "UInt64::MAX" (some (.array .field 8))) ]) <|
  .letValue (.bind "v14")
    (.call "Blake2b512::u64_xor" (some []) [.index (.var "iv_w") 6, .var "f0"]) <|
  .letValue (.bind "v")
    (.builtin (.ascribe (.array (.array .field 8) 16))
      [.array
        [.index (.var "h") 0, .index (.var "h") 1, .index (.var "h") 2, .index (.var "h") 3,
         .index (.var "h") 4, .index (.var "h") 5, .index (.var "h") 6, .index (.var "h") 7,
         .index (.var "iv_w") 0, .index (.var "iv_w") 1, .index (.var "iv_w") 2, .index (.var "iv_w") 3,
         .var "v12", .var "v13", .var "v14", .index (.var "iv_w") 7]]) <|
  .letValue (.bind "v") (.call "Blake2b512::blake2b_round" (some []) [.var "v", .var "m"]) <|
  .letValue (.bind "v") (.call "Blake2b512::blake2b_round" (some [])
    [.var "v", b2PermM [14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3]]) <|
  .letValue (.bind "v") (.call "Blake2b512::blake2b_round" (some [])
    [.var "v", b2PermM [11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4]]) <|
  .letValue (.bind "v") (.call "Blake2b512::blake2b_round" (some [])
    [.var "v", b2PermM [7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8]]) <|
  .letValue (.bind "v") (.call "Blake2b512::blake2b_round" (some [])
    [.var "v", b2PermM [9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13]]) <|
  .letValue (.bind "v") (.call "Blake2b512::blake2b_round" (some [])
    [.var "v", b2PermM [2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9]]) <|
  .letValue (.bind "v") (.call "Blake2b512::blake2b_round" (some [])
    [.var "v", b2PermM [12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11]]) <|
  .letValue (.bind "v") (.call "Blake2b512::blake2b_round" (some [])
    [.var "v", b2PermM [13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10]]) <|
  .letValue (.bind "v") (.call "Blake2b512::blake2b_round" (some [])
    [.var "v", b2PermM [6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5]]) <|
  .letValue (.bind "v") (.call "Blake2b512::blake2b_round" (some [])
    [.var "v", b2PermM [10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0]]) <|
  .letValue (.bind "v") (.call "Blake2b512::blake2b_round" (some []) [.var "v", .var "m"]) <|
  .letValue (.bind "v") (.call "Blake2b512::blake2b_round" (some [])
    [.var "v", b2PermM [14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3]]) <|
  .array ((List.range 8).map fun i =>
    .call "Blake2b512::u64_xor" (some [])
      [.index (.var "h") i,
       .call "Blake2b512::u64_xor" (some []) [.index (.var "v") i, .index (.var "v") (i + 8)]])

/-- World hypothesis for a Formal Aiur world containing `Aiur.Library.Blake2b512` atop
`Blake3LibraryWorld` (reusing its `UInt8` maps and helper functions). -/
structure Blake2b512LibraryWorld (world : World F) : Prop where
  b3 : Blake3LibraryWorld world
  const_bytes : ∀ n ∈ blake2bByteNums,
    world.constant s!"UInt8::BYTE_{n}" .field = .ok (.literal (n : F))
  const_u64_zero : world.constant "UInt64::ZERO" (.array .field 8) =
    .ok (.repeat (.global "UInt8::BYTE_0" (some .field)) 8)
  const_u64_max : world.constant "UInt64::MAX" (.array .field 8) =
    .ok (.repeat (.global "UInt8::BYTE_255" (some .field)) 8)
  lo32 : WorldHasFn world "Blake2b512::lo32" ["w"] b2Lo32Body
  hi32 : WorldHasFn world "Blake2b512::hi32" ["w"] b2Hi32Body
  u64_xor : WorldHasFn world "Blake2b512::u64_xor" ["a", "b"] b2U64XorBody
  add3_xor_rotr32 : WorldHasFn world "Blake2b512::add3_xor_rotr32" ["a", "b", "x", "d"] b2Add3XorRotr32Body
  add2_xor_rotr24 : WorldHasFn world "Blake2b512::add2_xor_rotr24" ["c", "d", "b"] b2Add2XorRotr24Body
  add3_xor_rotr16 : WorldHasFn world "Blake2b512::add3_xor_rotr16" ["a", "b", "y", "d"] b2Add3XorRotr16Body
  add2_xor_rotr63 : WorldHasFn world "Blake2b512::add2_xor_rotr63" ["c", "d", "b"] b2Add2XorRotr63Body
  g_fn : WorldHasFn world "Blake2b512::g_fn" ["a", "b", "c", "d", "x", "y"] b2GFnBody
  blake2b_round : WorldHasFn world "Blake2b512::blake2b_round" ["v", "m"] b2RoundBody
  iv : WorldHasFn world "Blake2b512::iv" [] b2IvBody
  compress : WorldHasFn world "Blake2b512::compress" ["h", "m", "t_lo", "t_hi", "is_last"] b2CompressBody

/-- Computable checker verifying all constants and all 11 elaborated `Blake2b512::*` functions. -/
def checkBlake2b512Functions (s : Generic.Source F) : Bool :=
  let checkFn (nm : String) (ps : List String) (body : Aiur.Generic.Expr F) : Bool :=
    match s.program.findFunction? nm with
    | some f => f.typeParams.isEmpty && (f.params.map Prod.fst == ps) && (f.body == body)
    | none => false
  let checkBytes : Bool :=
    blake2bByteNums.all fun n =>
      match elaborateConst s.program s!"UInt8::BYTE_{n}" .field with
      | .ok p => p == .literal (n : F)
      | .error _ => false
  let checkU64Zero : Bool :=
    match elaborateConst s.program "UInt64::ZERO" (.array .field 8) with
    | .ok p => p == .repeat (.global "UInt8::BYTE_0" (some .field)) 8
    | .error _ => false
  let checkU64Max : Bool :=
    match elaborateConst s.program "UInt64::MAX" (.array .field 8) with
    | .ok p => p == .repeat (.global "UInt8::BYTE_255" (some .field)) 8
    | .error _ => false
  checkBytes && checkU64Zero && checkU64Max &&
  checkFn "Blake2b512::lo32" ["w"] b2Lo32Body &&
  checkFn "Blake2b512::hi32" ["w"] b2Hi32Body &&
  checkFn "Blake2b512::u64_xor" ["a", "b"] b2U64XorBody &&
  checkFn "Blake2b512::add3_xor_rotr32" ["a", "b", "x", "d"] b2Add3XorRotr32Body &&
  checkFn "Blake2b512::add2_xor_rotr24" ["c", "d", "b"] b2Add2XorRotr24Body &&
  checkFn "Blake2b512::add3_xor_rotr16" ["a", "b", "y", "d"] b2Add3XorRotr16Body &&
  checkFn "Blake2b512::add2_xor_rotr63" ["c", "d", "b"] b2Add2XorRotr63Body &&
  checkFn "Blake2b512::g_fn" ["a", "b", "c", "d", "x", "y"] b2GFnBody &&
  checkFn "Blake2b512::blake2b_round" ["v", "m"] b2RoundBody &&
  checkFn "Blake2b512::iv" [] b2IvBody &&
  checkFn "Blake2b512::compress" ["h", "m", "t_lo", "t_hi", "is_last"] b2CompressBody

/-- Complete executable world check for `Aiur.Library.Blake2b512` (atop `checkBlake3World`). -/
def checkBlake2b512World (s : Generic.Source F) : Bool :=
  checkBlake3World s && checkBlake2b512Functions s

theorem blake2b512LibraryWorld_of_check {s : Generic.Source F}
    (h : checkBlake2b512World s = true) : Blake2b512LibraryWorld s.world := by
  simp only [checkBlake2b512World, Bool.and_eq_true] at h
  obtain ⟨hb3, hfn⟩ := h
  have b3 := blake3LibraryWorld_of_check hb3
  simp only [checkBlake2b512Functions, Bool.and_eq_true, and_assoc] at hfn
  obtain ⟨hBytes, hU64Z, hU64M,
    hLo, hHi, hXor, hA3_32, hA2_24, hA3_16, hA2_63, hG, hRnd, hIv, hComp⟩ := hfn
  have constBytes : ∀ n ∈ blake2bByteNums,
      s.world.constant s!"UInt8::BYTE_{n}" .field = .ok (.literal (n : F)) := by
    intro n hn
    have hall := List.all_eq_true.mp hBytes n hn
    cases hel : elaborateConst s.program s!"UInt8::BYTE_{n}" .field with
    | error _ => rw [hel] at hall; cases hall
    | ok p =>
      rw [hel] at hall
      have hp : p = .literal (n : F) := beq_iff_eq.mp hall
      subst hp
      simpa [Generic.Source.world, sourceWorld] using hel
  have constZ : s.world.constant "UInt64::ZERO" (.array .field 8) =
      .ok (.repeat (.global "UInt8::BYTE_0" (some .field)) 8) := by
    cases hel : elaborateConst s.program "UInt64::ZERO" (.array .field 8) with
    | error _ => rw [hel] at hU64Z; cases hU64Z
    | ok p =>
      rw [hel] at hU64Z
      have hp := beq_iff_eq.mp hU64Z
      subst hp
      simpa [Generic.Source.world, sourceWorld] using hel
  have constM : s.world.constant "UInt64::MAX" (.array .field 8) =
      .ok (.repeat (.global "UInt8::BYTE_255" (some .field)) 8) := by
    cases hel : elaborateConst s.program "UInt64::MAX" (.array .field 8) with
    | error _ => rw [hel] at hU64M; cases hU64M
    | ok p =>
      rw [hel] at hU64M
      have hp := beq_iff_eq.mp hU64M
      subst hp
      simpa [Generic.Source.world, sourceWorld] using hel
  exact
    { b3 := b3
      const_bytes := constBytes
      const_u64_zero := constZ
      const_u64_max := constM
      lo32 := worldHasFn_of_check s (by decide) hLo
      hi32 := worldHasFn_of_check s (by decide) hHi
      u64_xor := worldHasFn_of_check s (by decide) hXor
      add3_xor_rotr32 := worldHasFn_of_check s (by decide) hA3_32
      add2_xor_rotr24 := worldHasFn_of_check s (by decide) hA2_24
      add3_xor_rotr16 := worldHasFn_of_check s (by decide) hA3_16
      add2_xor_rotr63 := worldHasFn_of_check s (by decide) hA2_63
      g_fn := worldHasFn_of_check s (by decide) hG
      blake2b_round := worldHasFn_of_check s (by decide) hRnd
      iv := worldHasFn_of_check s (by decide) hIv
      compress := worldHasFn_of_check s (by decide) hComp }

end WorldDefs

/-- Bundled operational `EvalFn` contracts for `Aiur.Library.Blake2b512` over any
`U32.Compatible F` field. -/
structure Blake2b512Contracts {F : Type} [Field F] [DecidableEq F] (world : World F) : Prop where
  lo32 : ∀ {w : UInt64} {r : SourceValue F} {h h' : Heap F},
    EvalFn world "Blake2b512::lo32" [u64v w] h r h' →
    r = .field ((w.toUInt32.toNat : Nat) : F) ∧ h' = h
  hi32 : ∀ {w : UInt64} {r : SourceValue F} {h h' : Heap F},
    EvalFn world "Blake2b512::hi32" [u64v w] h r h' →
    r = .field (((w >>> 32).toUInt32.toNat : Nat) : F) ∧ h' = h
  compress : ∀ {hd : Digest64} {m : Block} {tLo tHi : UInt64} {isLastF : F}
      {r : SourceValue F} {h h' : Heap F},
    EvalFn world "Blake2b512::compress"
      [digest64V hd, block128V m, u64v tLo, u64v tHi, .field isLastF] h r h' →
    r = digest64V (compress hd m tLo tHi (decide (isLastF ≠ 0))) ∧ h' = h


end IxCC.AiurBackend.Blake2bSpec
