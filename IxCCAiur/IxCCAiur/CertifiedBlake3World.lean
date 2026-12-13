import IxCCAiur.Blake3Spec

/-! # The compression sub-world of the Blake3 library

`Blake3CompressWorld` holds exactly the library facts that the operational contracts of
`Blake3::compress`, `Blake3::compress_init`, `Blake3::pack_word` and the digest conversions
`Blake3::digest_bytes`/`address_to_fields`/`address_from_fields` use: the `UInt8` lookup maps, the
byte constants, the elaborated `UInt8`/`UInt32`/`UInt64`/`Fields` primitives, and those Blake3
functions. It omits the streaming, layer and hashing functions, so a source whose Blake3 module
differs from `Aiur.Library.Blake3` only outside compression (such as `Aiur.Library.Blake3Narrow`)
still satisfies it.

* `checkBlake3CompressWorld` decides it on a prepared source (`blake3CompressWorld_of_check`).
* `Blake3Spec.Blake3LibraryWorld.toCompress` derives it from the full library world.
* `eval_compress`, `eval_compress_init`, `eval_pack_word`, `eval_digest_bytes`,
  `eval_address_to_fields_digestV` and `eval_address_from_fields` are the contracts of
  `Blake3Spec` restated over the sub-world, with the same proofs. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.Blake3Spec.CW

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.AiurBackend.Gadgets IxCC.AiurBackend.World IxCC.AiurBackend.TypedGadgets
open IxCC.AiurBackend.Blake3Spec

section Bodies

variable {F : Type} [Field F] [DecidableEq F]

private abbrev gByte (n : Nat) : Aiur.Generic.Expr F :=
  .global s!"UInt8::BYTE_{n}" (some .field)

private abbrev u8f (e : Aiur.Generic.Expr F) : Aiur.Generic.Expr F :=
  .call "UInt8::to_field" (some []) [e]

private def u8ToFieldBody : Aiur.Generic.Expr F := .var "byte"

private def u8FromFieldsBody : Aiur.Generic.Expr F :=
  .letValue .wildcard (.call "UInt8::range_pair" (some []) [.var "a", .var "b"])
    (.tuple [.var "a", .var "b"])

private def u8XorBody : Aiur.Generic.Expr F :=
  .call "UInt8::raw_xor" (some []) [.var "a", .var "b"]

private def u8XorSplit4Body : Aiur.Generic.Expr F :=
  .call "UInt8::raw_xor_split4" (some []) [.var "a", .var "b"]

private def u8XorSplit7Body : Aiur.Generic.Expr F :=
  .call "UInt8::raw_xor_split7" (some []) [.var "a", .var "b"]

private def u8XorCheckRightBody : Aiur.Generic.Expr F :=
  .tuple [.call "UInt8::raw_xor" (some []) [.var "a", .var "b"], .var "b"]

private def u8XorSplit4CheckRightBody : Aiur.Generic.Expr F :=
  .tuple [.call "UInt8::raw_xor_split4" (some []) [.var "a", .var "b"], .var "b"]

private def u8XorSplit7CheckRightBody : Aiur.Generic.Expr F :=
  .tuple [.call "UInt8::raw_xor_split7" (some []) [.var "a", .var "b"], .var "b"]

private def u8JoinBody : Aiur.Generic.Expr F :=
  .binary .add (.project (.var "high") 0) (.project (.var "low") 1)

private def u32FromBytesBody : Aiur.Generic.Expr F := .var "bytes"
private def u32ToBytesBody : Aiur.Generic.Expr F := .var "word"
private def u32CompactFieldBody : Aiur.Generic.Expr F := .var "word"

private def u32CompactBody : Aiur.Generic.Expr F :=
  .binary .add
    (.binary .add
      (.binary .add (u8f (.index (.var "word") 0))
        (.binary .mul (.literal (256 : F)) (u8f (.index (.var "word") 1))))
      (.binary .mul (.literal (65536 : F)) (u8f (.index (.var "word") 2))))
    (.binary .mul (.literal (16777216 : F)) (u8f (.index (.var "word") 3)))

private def u32FromFieldsBody : Aiur.Generic.Expr F :=
  .letValue (.tuple [.bind "b0", .bind "b1"])
    (.call "UInt8::from_fields" (some []) [.index (.var "raw") 0, .index (.var "raw") 1]) <|
  .letValue (.tuple [.bind "b2", .bind "b3"])
    (.call "UInt8::from_fields" (some []) [.index (.var "raw") 2, .index (.var "raw") 3]) <|
  .array [.var "b0", .var "b1", .var "b2", .var "b3"]

private def u32WordFieldsExpr (v : String) : Aiur.Generic.Expr F :=
  .array [u8f (.index (.var v) 0), u8f (.index (.var v) 1),
          u8f (.index (.var v) 2), u8f (.index (.var v) 3)]

private def u32AddBody : Aiur.Generic.Expr F :=
  .letValue (.bind "raw")
    (.hint (.array .field 4) (.tuple [u32WordFieldsExpr "a", u32WordFieldsExpr "b"]) "u32.add") <|
  .letValue (.bind "result") (.call "UInt32::from_fields" (some []) [.var "raw"]) <|
  .letValue (.bind "carry")
    (.binary .div
      (.binary .sub
        (.binary .add (.call "UInt32::compact" (some []) [.var "a"])
                      (.call "UInt32::compact" (some []) [.var "b"]))
        (.call "UInt32::compact" (some []) [.var "result"]))
      (.literal (4294967296 : F))) <|
  .letValue .wildcard
    (.builtin (.assertEq { message := some "u32 add carry", runtimeCheck := false })
      [.binary .mul (.var "carry") (.binary .sub (.var "carry") (.literal (1 : F))),
       .literal (0 : F)]) <|
  .var "result"

private def u32Add3Body : Aiur.Generic.Expr F :=
  .letValue (.bind "raw")
    (.hint (.array .field 4)
      (.tuple [u32WordFieldsExpr "a", u32WordFieldsExpr "b", u32WordFieldsExpr "c"]) "u32.add3") <|
  .letValue (.bind "result") (.call "UInt32::from_fields" (some []) [.var "raw"]) <|
  .letValue (.bind "carry")
    (.binary .div
      (.binary .sub
        (.binary .add
          (.binary .add (.call "UInt32::compact" (some []) [.var "a"])
                        (.call "UInt32::compact" (some []) [.var "b"]))
          (.call "UInt32::compact" (some []) [.var "c"]))
        (.call "UInt32::compact" (some []) [.var "result"]))
      (.literal (4294967296 : F))) <|
  .letValue .wildcard
    (.builtin (.assertEq { message := some "u32 add3 carry", runtimeCheck := false })
      [.binary .mul
         (.binary .mul (.var "carry") (.binary .sub (.var "carry") (.literal (1 : F))))
         (.binary .sub (.var "carry") (.literal (2 : F))),
       .literal (0 : F)]) <|
  .var "result"

private def u32XorBody : Aiur.Generic.Expr F :=
  .array
    [.call "UInt8::xor" (some []) [.index (.var "a") 0, .index (.var "b") 0],
     .call "UInt8::xor" (some []) [.index (.var "a") 1, .index (.var "b") 1],
     .call "UInt8::xor" (some []) [.index (.var "a") 2, .index (.var "b") 2],
     .call "UInt8::xor" (some []) [.index (.var "a") 3, .index (.var "b") 3]]

private def u32Rotr8Body : Aiur.Generic.Expr F :=
  .array [.index (.var "a") 1, .index (.var "a") 2, .index (.var "a") 3, .index (.var "a") 0]

private def u32Rotr16Body : Aiur.Generic.Expr F :=
  .array [.index (.var "a") 2, .index (.var "a") 3, .index (.var "a") 0, .index (.var "a") 1]

private def u32XorRotr7Body : Aiur.Generic.Expr F :=
  .letValue (.bind "p0") (.call "UInt8::xor_split7" (some []) [.index (.var "a") 0, .index (.var "b") 0]) <|
  .letValue (.bind "p1") (.call "UInt8::xor_split7" (some []) [.index (.var "a") 1, .index (.var "b") 1]) <|
  .letValue (.bind "p2") (.call "UInt8::xor_split7" (some []) [.index (.var "a") 2, .index (.var "b") 2]) <|
  .letValue (.bind "p3") (.call "UInt8::xor_split7" (some []) [.index (.var "a") 3, .index (.var "b") 3]) <|
  .array
    [.call "UInt8::join7" (some []) [.var "p0", .var "p1"],
     .call "UInt8::join7" (some []) [.var "p1", .var "p2"],
     .call "UInt8::join7" (some []) [.var "p2", .var "p3"],
     .call "UInt8::join7" (some []) [.var "p3", .var "p0"]]

private def u32XorRotr12Body : Aiur.Generic.Expr F :=
  .letValue (.bind "p0") (.call "UInt8::xor_split4" (some []) [.index (.var "a") 0, .index (.var "b") 0]) <|
  .letValue (.bind "p1") (.call "UInt8::xor_split4" (some []) [.index (.var "a") 1, .index (.var "b") 1]) <|
  .letValue (.bind "p2") (.call "UInt8::xor_split4" (some []) [.index (.var "a") 2, .index (.var "b") 2]) <|
  .letValue (.bind "p3") (.call "UInt8::xor_split4" (some []) [.index (.var "a") 3, .index (.var "b") 3]) <|
  .array
    [.call "UInt8::join4" (some []) [.var "p1", .var "p2"],
     .call "UInt8::join4" (some []) [.var "p2", .var "p3"],
     .call "UInt8::join4" (some []) [.var "p3", .var "p0"],
     .call "UInt8::join4" (some []) [.var "p0", .var "p1"]]

private def u32Add3XorRotrBody (o0 o1 o2 o3 : String) : Aiur.Generic.Expr F :=
  .letValue (.bind "raw")
    (.hint (.array .field 4)
      (.tuple [u32WordFieldsExpr "a", u32WordFieldsExpr "b", u32WordFieldsExpr "c"]) "u32.add3") <|
  .letValue (.tuple [.bind "x0", .bind "r0"])
    (.call "UInt8::xor_check_right" (some []) [.index (.var "d") 0, .index (.var "raw") 0]) <|
  .letValue (.tuple [.bind "x1", .bind "r1"])
    (.call "UInt8::xor_check_right" (some []) [.index (.var "d") 1, .index (.var "raw") 1]) <|
  .letValue (.tuple [.bind "x2", .bind "r2"])
    (.call "UInt8::xor_check_right" (some []) [.index (.var "d") 2, .index (.var "raw") 2]) <|
  .letValue (.tuple [.bind "x3", .bind "r3"])
    (.call "UInt8::xor_check_right" (some []) [.index (.var "d") 3, .index (.var "raw") 3]) <|
  .letValue (.bind "result") (.array [.var "r0", .var "r1", .var "r2", .var "r3"]) <|
  .letValue (.bind "carry")
    (.binary .div
      (.binary .sub
        (.binary .add
          (.binary .add (.call "UInt32::compact" (some []) [.var "a"])
                        (.call "UInt32::compact" (some []) [.var "b"]))
          (.call "UInt32::compact" (some []) [.var "c"]))
        (.call "UInt32::compact" (some []) [.var "result"]))
      (.literal (4294967296 : F))) <|
  .letValue .wildcard
    (.builtin (.assertEq { message := some "u32 add3 carry", runtimeCheck := false })
      [.binary .mul
         (.binary .mul (.var "carry") (.binary .sub (.var "carry") (.literal (1 : F))))
         (.binary .sub (.var "carry") (.literal (2 : F))),
       .literal (0 : F)]) <|
  .tuple [.var "result", .array [.var o0, .var o1, .var o2, .var o3]]

private def u32Add3XorRotr16Body : Aiur.Generic.Expr F :=
  u32Add3XorRotrBody "x2" "x3" "x0" "x1"

private def u32Add3XorRotr8Body : Aiur.Generic.Expr F :=
  u32Add3XorRotrBody "x1" "x2" "x3" "x0"

private def u32AddXorRotr12Body : Aiur.Generic.Expr F :=
  .letValue (.bind "raw")
    (.hint (.array .field 4) (.tuple [u32WordFieldsExpr "c", u32WordFieldsExpr "d"]) "u32.add") <|
  .letValue (.tuple [.bind "p0", .bind "r0"])
    (.call "UInt8::xor_split4_check_right" (some []) [.index (.var "b") 0, .index (.var "raw") 0]) <|
  .letValue (.tuple [.bind "p1", .bind "r1"])
    (.call "UInt8::xor_split4_check_right" (some []) [.index (.var "b") 1, .index (.var "raw") 1]) <|
  .letValue (.tuple [.bind "p2", .bind "r2"])
    (.call "UInt8::xor_split4_check_right" (some []) [.index (.var "b") 2, .index (.var "raw") 2]) <|
  .letValue (.tuple [.bind "p3", .bind "r3"])
    (.call "UInt8::xor_split4_check_right" (some []) [.index (.var "b") 3, .index (.var "raw") 3]) <|
  .letValue (.bind "result") (.array [.var "r0", .var "r1", .var "r2", .var "r3"]) <|
  .letValue (.bind "carry")
    (.binary .div
      (.binary .sub
        (.binary .add (.call "UInt32::compact" (some []) [.var "c"])
                      (.call "UInt32::compact" (some []) [.var "d"]))
        (.call "UInt32::compact" (some []) [.var "result"]))
      (.literal (4294967296 : F))) <|
  .letValue .wildcard
    (.builtin (.assertEq { message := some "u32 add carry", runtimeCheck := false })
      [.binary .mul (.var "carry") (.binary .sub (.var "carry") (.literal (1 : F))),
       .literal (0 : F)]) <|
  .tuple [.var "result",
    .array
      [.call "UInt8::join4" (some []) [.var "p1", .var "p2"],
       .call "UInt8::join4" (some []) [.var "p2", .var "p3"],
       .call "UInt8::join4" (some []) [.var "p3", .var "p0"],
       .call "UInt8::join4" (some []) [.var "p0", .var "p1"]]]

private def u32AddXorRotr7Body : Aiur.Generic.Expr F :=
  .letValue (.bind "raw")
    (.hint (.array .field 4) (.tuple [u32WordFieldsExpr "c", u32WordFieldsExpr "d"]) "u32.add") <|
  .letValue (.tuple [.bind "p0", .bind "r0"])
    (.call "UInt8::xor_split7_check_right" (some []) [.index (.var "b") 0, .index (.var "raw") 0]) <|
  .letValue (.tuple [.bind "p1", .bind "r1"])
    (.call "UInt8::xor_split7_check_right" (some []) [.index (.var "b") 1, .index (.var "raw") 1]) <|
  .letValue (.tuple [.bind "p2", .bind "r2"])
    (.call "UInt8::xor_split7_check_right" (some []) [.index (.var "b") 2, .index (.var "raw") 2]) <|
  .letValue (.tuple [.bind "p3", .bind "r3"])
    (.call "UInt8::xor_split7_check_right" (some []) [.index (.var "b") 3, .index (.var "raw") 3]) <|
  .letValue (.bind "result") (.array [.var "r0", .var "r1", .var "r2", .var "r3"]) <|
  .letValue (.bind "carry")
    (.binary .div
      (.binary .sub
        (.binary .add (.call "UInt32::compact" (some []) [.var "c"])
                      (.call "UInt32::compact" (some []) [.var "d"]))
        (.call "UInt32::compact" (some []) [.var "result"]))
      (.literal (4294967296 : F))) <|
  .letValue .wildcard
    (.builtin (.assertEq { message := some "u32 add carry", runtimeCheck := false })
      [.binary .mul (.var "carry") (.binary .sub (.var "carry") (.literal (1 : F))),
       .literal (0 : F)]) <|
  .tuple [.var "result",
    .array
      [.call "UInt8::join7" (some []) [.var "p0", .var "p1"],
       .call "UInt8::join7" (some []) [.var "p1", .var "p2"],
       .call "UInt8::join7" (some []) [.var "p2", .var "p3"],
       .call "UInt8::join7" (some []) [.var "p3", .var "p0"]]]

private def u64IsZeroBody : Aiur.Generic.Expr F :=
  .matchValue (.var "x")
    [(.array (List.replicate 8 (.global "UInt8::BYTE_0" (some .field))), .literal (1 : F)),
     (.wildcard, .literal (0 : F))]

private def wrappingSuccArm (i : Nat) : Aiur.Generic.Expr F :=
  .array ((List.range 8).map fun j =>
    if j < i then gByte 0
    else if j == i then
      .call "UInt8::from_field" (some []) [.binary .add (u8f (.var s!"b{i}")) (.literal (1 : F))]
    else .var s!"b{j}")

private def wrappingSuccMatch : Nat → Aiur.Generic.Expr F
  | 0 => .array (List.replicate 8 (gByte 0))
  | k + 1 =>
    let idx := 8 - (k + 1)
    .matchValue (u8f (.var s!"b{idx}"))
      [(.literal (255 : F), wrappingSuccMatch k),
       (.wildcard, wrappingSuccArm idx)]

private def u64WrappingSuccBody : Aiur.Generic.Expr F :=
  .letValue (.array [.bind "b0", .bind "b1", .bind "b2", .bind "b3",
                     .bind "b4", .bind "b5", .bind "b6", .bind "b7"]) (.var "bytes")
    (wrappingSuccMatch 8)

private def fieldsIsZeroBody : Aiur.Generic.Expr F :=
  .matchValue (.var "x") [(.literal (0 : F), .literal (1 : F)), (.wildcard, .literal (0 : F))]

private def blake3IvBody : Aiur.Generic.Expr F :=
  .array (ivWordBytes.map fun (a, b, c, d) =>
    .call "UInt32::from_bytes" (some []) [.array [gByte a, gByte b, gByte c, gByte d]])

private def blake3GFunctionBody : Aiur.Generic.Expr F :=
  .letValue (.tuple [.bind "a", .bind "d"])
    (.call "UInt32::add3_xor_rotr16" (some []) [.var "a", .var "b", .var "x", .var "d"]) <|
  .letValue (.tuple [.bind "c", .bind "b"])
    (.call "UInt32::add_xor_rotr12" (some []) [.var "c", .var "d", .var "b"]) <|
  .letValue (.tuple [.bind "a", .bind "d"])
    (.call "UInt32::add3_xor_rotr8" (some []) [.var "a", .var "b", .var "y", .var "d"]) <|
  .letValue (.tuple [.bind "c", .bind "b"])
    (.call "UInt32::add_xor_rotr7" (some []) [.var "c", .var "d", .var "b"]) <|
  .array [.var "a", .var "b", .var "c", .var "d"]

/-- One `g` step inside `Blake3::compress_inner_j`. -/
def gStep (a b c d : Fin 16) (jx jy : Nat) (rest : Aiur.Generic.Expr F) : Aiur.Generic.Expr F :=
  .letValue (.array [.bind "a", .bind "b", .bind "c", .bind "d"])
    (.call "Blake3::g_function" (some [])
      [.index (.var "state") a.val, .index (.var "state") b.val,
       .index (.var "state") c.val, .index (.var "state") d.val,
       .index (.var "state") (16 + jx), .index (.var "state") (16 + jy)]) <|
  .letValue (.bind "state") (.update [[.index a.val 32]] [.var "state", .var "a"]) <|
  .letValue (.bind "state") (.update [[.index b.val 32]] [.var "state", .var "b"]) <|
  .letValue (.bind "state") (.update [[.index c.val 32]] [.var "state", .var "c"]) <|
  .letValue (.bind "state") (.update [[.index d.val 32]] [.var "state", .var "d"]) <|
  rest

private def blake3CijBody : Aiur.Generic.Expr F :=
  gStep 0 4 8 12 0 1 <|
  gStep 1 5 9 13 2 3 <|
  gStep 2 6 10 14 4 5 <|
  gStep 3 7 11 15 6 7 <|
  gStep 0 5 10 15 8 9 <|
  gStep 1 6 11 12 10 11 <|
  gStep 2 7 8 13 12 13 <|
  gStep 3 4 9 14 14 15 <|
  .var "state"

/-- The 32 word indices emitted by `Blake3::permute_state`. -/
private def permuteStateIndices : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
   18, 22, 19, 26, 23, 16, 20, 29, 17, 27, 28, 21, 25, 30, 31, 24]

private def blake3PermuteStateBody : Aiur.Generic.Expr F :=
  .array (permuteStateIndices.map fun i => .index (.var "state") i)

private def blake3CompressInitBody : Aiur.Generic.Expr F :=
  .call "Blake3::compress" (some [])
    [.var "chaining_value", .var "block_words", .var "counter", .var "block_len", .var "flags"]

/-- The 16 message-word permutation index pairs `(dst_slot, src_slot)` in BLAKE3. -/
def permutePairs : List (Fin 16 × Fin 16) :=
  [(0, 2), (1, 6), (2, 3), (3, 10), (4, 7), (5, 0), (6, 4), (7, 13),
   (8, 1), (9, 11), (10, 12), (11, 5), (12, 9), (13, 14), (14, 15), (15, 8)]

private def finalizeOutputsExpr : Nat → Aiur.Generic.Expr F
  | 0 => .array ((List.range 8).map fun i => .var s!"output{i}")
  | k + 1 =>
    let idx := 8 - (k + 1)
    .letValue (.bind s!"output{idx}")
      (.call "UInt32::xor" (some []) [.index (.var "s7") idx, .index (.var "s7") (idx + 8)])
      (finalizeOutputsExpr k)

private def blake3CompressBody : Aiur.Generic.Expr F :=
  .letValue (.bind "IV") (.call "Blake3::iv" (some []) []) <|
  .letValue (.bind "IV0") (.index (.var "IV") 0) <|
  .letValue (.bind "IV1") (.index (.var "IV") 1) <|
  .letValue (.bind "IV2") (.index (.var "IV") 2) <|
  .letValue (.bind "IV3") (.index (.var "IV") 3) <|
  .letValue (.bind "counter_low")
    (.call "UInt32::from_bytes" (some []) [.slice (.var "counter") 0 (some 4)]) <|
  .letValue (.bind "counter_high")
    (.call "UInt32::from_bytes" (some []) [.slice (.var "counter") 4 (some 8)]) <|
  .letValue (.bind "block_len_u32")
    (.call "UInt32::from_bytes" (some [])
      [.array [.call "UInt8::from_field" (some []) [.var "block_len"], gByte 0, gByte 0, gByte 0]]) <|
  .letValue (.bind "flags_u32")
    (.call "UInt32::from_bytes" (some [])
      [.array [.call "UInt8::from_field" (some []) [.var "flags"], gByte 0, gByte 0, gByte 0]]) <|
  .letValue (.bind "s0")
    (.builtin (.ascribe (.array (.array .field 4) 32))
      [.array
        ((List.range 8).map (fun i => .index (.var "chaining_value") i) ++
         [.var "IV0", .var "IV1", .var "IV2", .var "IV3",
          .var "counter_low", .var "counter_high", .var "block_len_u32", .var "flags_u32"] ++
         (List.range 16).map (fun i => .index (.var "block_words") i))]) <|
  .letValue (.bind "s1")
    (.call "Blake3::permute_state" (some []) [.call "Blake3::compress_inner_j" (some []) [.var "s0"]]) <|
  .letValue (.bind "s2")
    (.call "Blake3::permute_state" (some []) [.call "Blake3::compress_inner_j" (some []) [.var "s1"]]) <|
  .letValue (.bind "s3")
    (.call "Blake3::permute_state" (some []) [.call "Blake3::compress_inner_j" (some []) [.var "s2"]]) <|
  .letValue (.bind "s4")
    (.call "Blake3::permute_state" (some []) [.call "Blake3::compress_inner_j" (some []) [.var "s3"]]) <|
  .letValue (.bind "s5")
    (.call "Blake3::permute_state" (some []) [.call "Blake3::compress_inner_j" (some []) [.var "s4"]]) <|
  .letValue (.bind "s6")
    (.call "Blake3::permute_state" (some []) [.call "Blake3::compress_inner_j" (some []) [.var "s5"]]) <|
  .letValue (.bind "s7")
    (.call "Blake3::compress_inner_j" (some []) [.var "s6"]) <|
  finalizeOutputsExpr 8

/-- The 64 byte binder names `b0 .. b63` used in `Blake3::take_block` and `bytes_to_block`. -/

private def blake3PackWordBody : Aiur.Generic.Expr F :=
  .call "UInt32::compact_field" (some []) [.call "UInt32::compact" (some []) [.var "w"]]

private def digestBytesGo : Nat → Aiur.Generic.Expr F
  | 0 => .array ((List.range 32).map fun i => .index (.var s!"b{i / 4}") (i % 4))
  | k + 1 =>
    let idx := 8 - (k + 1)
    .letValue (.bind s!"b{idx}")
      (.call "UInt32::to_bytes" (some []) [.index (.var "digest") idx])
      (digestBytesGo k)

private def blake3DigestBytesBody : Aiur.Generic.Expr F := digestBytesGo 8

private def blake3AddressToFieldsBody : Aiur.Generic.Expr F :=
  .array ((List.range 32).map fun i => u8f (.index (.var "bytes") i))

private def addrFromFieldsGo : Nat → Aiur.Generic.Expr F
  | 0 => .array ((List.range 32).map fun i => .var s!"b{i}")
  | k + 1 =>
    let idx := 16 - (k + 1)
    let i0 := 2 * idx
    let i1 := 2 * idx + 1
    .letValue (.tuple [.bind s!"b{i0}", .bind s!"b{i1}"])
      (.call "UInt8::from_fields" (some []) [.index (.var "raw") i0, .index (.var "raw") i1])
      (addrFromFieldsGo k)

private def blake3AddressFromFieldsBody : Aiur.Generic.Expr F := addrFromFieldsGo 16


/-- The compression sub-world of the Blake3 library world. -/
structure Blake3CompressWorld (world : World F) : Prop where
  maps : Blake3MapSpec world
  constDepth_pos : 0 < world.constDepth
  const_bytes : ∀ n ∈ ivByteNums, world.constant s!"UInt8::BYTE_{n}" .field = .ok (.literal (n : F))
  u8_to_field : WorldHasFn world "UInt8::to_field" ["byte"] u8ToFieldBody
  u8_from_fields : WorldHasFn world "UInt8::from_fields" ["a", "b"] u8FromFieldsBody
  u8_xor : WorldHasFn world "UInt8::xor" ["a", "b"] u8XorBody
  u8_xor_split4 : WorldHasFn world "UInt8::xor_split4" ["a", "b"] u8XorSplit4Body
  u8_xor_split7 : WorldHasFn world "UInt8::xor_split7" ["a", "b"] u8XorSplit7Body
  u8_xor_check_right : WorldHasFn world "UInt8::xor_check_right" ["a", "b"] u8XorCheckRightBody
  u8_xor_split4_check_right : WorldHasFn world "UInt8::xor_split4_check_right" ["a", "b"] u8XorSplit4CheckRightBody
  u8_xor_split7_check_right : WorldHasFn world "UInt8::xor_split7_check_right" ["a", "b"] u8XorSplit7CheckRightBody
  u8_join4 : WorldHasFn world "UInt8::join4" ["high", "low"] u8JoinBody
  u8_join7 : WorldHasFn world "UInt8::join7" ["high", "low"] u8JoinBody
  u32_from_bytes : WorldHasFn world "UInt32::from_bytes" ["bytes"] u32FromBytesBody
  u32_to_bytes : WorldHasFn world "UInt32::to_bytes" ["word"] u32ToBytesBody
  u32_compact_field : WorldHasFn world "UInt32::compact_field" ["word"] u32CompactFieldBody
  u32_compact : WorldHasFn world "UInt32::compact" ["word"] u32CompactBody
  u32_from_fields : WorldHasFn world "UInt32::from_fields" ["raw"] u32FromFieldsBody
  u32_add : WorldHasFn world "UInt32::add" ["a", "b"] u32AddBody
  u32_add3 : WorldHasFn world "UInt32::add3" ["a", "b", "c"] u32Add3Body
  u32_xor : WorldHasFn world "UInt32::xor" ["a", "b"] u32XorBody
  u32_rotr8 : WorldHasFn world "UInt32::rotr8" ["a"] u32Rotr8Body
  u32_rotr16 : WorldHasFn world "UInt32::rotr16" ["a"] u32Rotr16Body
  u32_xor_rotr7 : WorldHasFn world "UInt32::xor_rotr7" ["a", "b"] u32XorRotr7Body
  u32_xor_rotr12 : WorldHasFn world "UInt32::xor_rotr12" ["a", "b"] u32XorRotr12Body
  u32_add3_xor_rotr16 : WorldHasFn world "UInt32::add3_xor_rotr16" ["a", "b", "c", "d"] u32Add3XorRotr16Body
  u32_add3_xor_rotr8 : WorldHasFn world "UInt32::add3_xor_rotr8" ["a", "b", "c", "d"] u32Add3XorRotr8Body
  u32_add_xor_rotr12 : WorldHasFn world "UInt32::add_xor_rotr12" ["c", "d", "b"] u32AddXorRotr12Body
  u32_add_xor_rotr7 : WorldHasFn world "UInt32::add_xor_rotr7" ["c", "d", "b"] u32AddXorRotr7Body
  u64_is_zero : WorldHasFn world "UInt64::is_zero" ["x"] u64IsZeroBody
  u64_wrapping_succ : WorldHasFn world "UInt64::wrapping_succ" ["bytes"] u64WrappingSuccBody
  fields_is_zero : WorldHasFn world "Fields::is_zero" ["x"] fieldsIsZeroBody
  blake3_iv : WorldHasFn world "Blake3::iv" [] blake3IvBody
  blake3_g_function : WorldHasFn world "Blake3::g_function" ["a", "b", "c", "d", "x", "y"] blake3GFunctionBody
  blake3_compress_inner_j : WorldHasFn world "Blake3::compress_inner_j" ["state"] blake3CijBody
  blake3_permute_state : WorldHasFn world "Blake3::permute_state" ["state"] blake3PermuteStateBody
  blake3_compress_init : WorldHasFn world "Blake3::compress_init"
    ["chaining_value", "block_words", "counter", "block_len", "flags"] blake3CompressInitBody
  blake3_compress : WorldHasFn world "Blake3::compress"
    ["chaining_value", "block_words", "counter", "block_len", "flags"] blake3CompressBody
  blake3_pack_word : WorldHasFn world "Blake3::pack_word" ["w"] blake3PackWordBody
  blake3_digest_bytes : WorldHasFn world "Blake3::digest_bytes" ["digest"] blake3DigestBytesBody
  blake3_address_to_fields : WorldHasFn world "Blake3::address_to_fields" ["bytes"] blake3AddressToFieldsBody
  blake3_address_from_fields : WorldHasFn world "Blake3::address_from_fields" ["raw"] blake3AddressFromFieldsBody

/-- Decides `Blake3CompressWorld` on a prepared source: the `UInt8` tables, the byte constants and
the elaborated functions of the sub-world. -/
def checkBlake3CompressWorld (s : Generic.Source F) : Bool :=
  let checkFn (nm : String) (ps : List String) (body : Aiur.Generic.Expr F) : Bool :=
    match s.program.findFunction? nm with
    | some f => f.typeParams.isEmpty && (f.params.map Prod.fst == ps) && (f.body == body)
    | none => false
  checkBlake3Tables s &&
  (ivByteNums.all fun n =>
    match elaborateConst s.program s!"UInt8::BYTE_{n}" .field with
    | .ok p => p == .literal (n : F)
    | .error _ => false) &&
  checkFn "UInt8::to_field" ["byte"] u8ToFieldBody &&
  checkFn "UInt8::from_fields" ["a", "b"] u8FromFieldsBody &&
  checkFn "UInt8::xor" ["a", "b"] u8XorBody &&
  checkFn "UInt8::xor_split4" ["a", "b"] u8XorSplit4Body &&
  checkFn "UInt8::xor_split7" ["a", "b"] u8XorSplit7Body &&
  checkFn "UInt8::xor_check_right" ["a", "b"] u8XorCheckRightBody &&
  checkFn "UInt8::xor_split4_check_right" ["a", "b"] u8XorSplit4CheckRightBody &&
  checkFn "UInt8::xor_split7_check_right" ["a", "b"] u8XorSplit7CheckRightBody &&
  checkFn "UInt8::join4" ["high", "low"] u8JoinBody &&
  checkFn "UInt8::join7" ["high", "low"] u8JoinBody &&
  checkFn "UInt32::from_bytes" ["bytes"] u32FromBytesBody &&
  checkFn "UInt32::to_bytes" ["word"] u32ToBytesBody &&
  checkFn "UInt32::compact_field" ["word"] u32CompactFieldBody &&
  checkFn "UInt32::compact" ["word"] u32CompactBody &&
  checkFn "UInt32::from_fields" ["raw"] u32FromFieldsBody &&
  checkFn "UInt32::add" ["a", "b"] u32AddBody &&
  checkFn "UInt32::add3" ["a", "b", "c"] u32Add3Body &&
  checkFn "UInt32::xor" ["a", "b"] u32XorBody &&
  checkFn "UInt32::rotr8" ["a"] u32Rotr8Body &&
  checkFn "UInt32::rotr16" ["a"] u32Rotr16Body &&
  checkFn "UInt32::xor_rotr7" ["a", "b"] u32XorRotr7Body &&
  checkFn "UInt32::xor_rotr12" ["a", "b"] u32XorRotr12Body &&
  checkFn "UInt32::add3_xor_rotr16" ["a", "b", "c", "d"] u32Add3XorRotr16Body &&
  checkFn "UInt32::add3_xor_rotr8" ["a", "b", "c", "d"] u32Add3XorRotr8Body &&
  checkFn "UInt32::add_xor_rotr12" ["c", "d", "b"] u32AddXorRotr12Body &&
  checkFn "UInt32::add_xor_rotr7" ["c", "d", "b"] u32AddXorRotr7Body &&
  checkFn "UInt64::is_zero" ["x"] u64IsZeroBody &&
  checkFn "UInt64::wrapping_succ" ["bytes"] u64WrappingSuccBody &&
  checkFn "Fields::is_zero" ["x"] fieldsIsZeroBody &&
  checkFn "Blake3::iv" [] blake3IvBody &&
  checkFn "Blake3::g_function" ["a", "b", "c", "d", "x", "y"] blake3GFunctionBody &&
  checkFn "Blake3::compress_inner_j" ["state"] blake3CijBody &&
  checkFn "Blake3::permute_state" ["state"] blake3PermuteStateBody &&
  checkFn "Blake3::compress_init"
    ["chaining_value", "block_words", "counter", "block_len", "flags"] blake3CompressInitBody &&
  checkFn "Blake3::compress"
    ["chaining_value", "block_words", "counter", "block_len", "flags"] blake3CompressBody &&
  checkFn "Blake3::pack_word" ["w"] blake3PackWordBody &&
  checkFn "Blake3::digest_bytes" ["digest"] blake3DigestBytesBody &&
  checkFn "Blake3::address_to_fields" ["bytes"] blake3AddressToFieldsBody &&
  checkFn "Blake3::address_from_fields" ["raw"] blake3AddressFromFieldsBody

local macro "b3_lib_name" : tactic => `(tactic| first | decide | simp)

theorem blake3CompressWorld_of_check {s : Generic.Source F}
    (h : checkBlake3CompressWorld s = true) : Blake3CompressWorld s.world := by
  simp only [checkBlake3CompressWorld, Bool.and_eq_true, and_assoc] at h
  obtain ⟨htables, hBytes, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38⟩ := h
  have constBytes : ∀ n ∈ ivByteNums,
      s.world.constant s!"UInt8::BYTE_{n}" .field = .ok (.literal (n : F)) := by
    intro n hn
    have hall := List.all_eq_true.mp hBytes n hn
    cases hc : elaborateConst s.program s!"UInt8::BYTE_{n}" .field with
    | error _ => rw [hc] at hall; simp at hall
    | ok p =>
      rw [hc] at hall
      simp only [beq_iff_eq] at hall
      rw [Generic.Source.world, sourceWorld]
      simp only [hc, hall, Except.mapError]
  exact
    { maps := blake3MapSpec_of_source s (blake3TablesMatch_of_check htables)
      constDepth_pos := Nat.succ_pos _
      const_bytes := constBytes
      u8_to_field := worldHasFn_of_check s (by b3_lib_name) h0
      u8_from_fields := worldHasFn_of_check s (by b3_lib_name) h1
      u8_xor := worldHasFn_of_check s (by b3_lib_name) h2
      u8_xor_split4 := worldHasFn_of_check s (by b3_lib_name) h3
      u8_xor_split7 := worldHasFn_of_check s (by b3_lib_name) h4
      u8_xor_check_right := worldHasFn_of_check s (by b3_lib_name) h5
      u8_xor_split4_check_right := worldHasFn_of_check s (by b3_lib_name) h6
      u8_xor_split7_check_right := worldHasFn_of_check s (by b3_lib_name) h7
      u8_join4 := worldHasFn_of_check s (by b3_lib_name) h8
      u8_join7 := worldHasFn_of_check s (by b3_lib_name) h9
      u32_from_bytes := worldHasFn_of_check s (by b3_lib_name) h10
      u32_to_bytes := worldHasFn_of_check s (by b3_lib_name) h11
      u32_compact_field := worldHasFn_of_check s (by b3_lib_name) h12
      u32_compact := worldHasFn_of_check s (by b3_lib_name) h13
      u32_from_fields := worldHasFn_of_check s (by b3_lib_name) h14
      u32_add := worldHasFn_of_check s (by b3_lib_name) h15
      u32_add3 := worldHasFn_of_check s (by b3_lib_name) h16
      u32_xor := worldHasFn_of_check s (by b3_lib_name) h17
      u32_rotr8 := worldHasFn_of_check s (by b3_lib_name) h18
      u32_rotr16 := worldHasFn_of_check s (by b3_lib_name) h19
      u32_xor_rotr7 := worldHasFn_of_check s (by b3_lib_name) h20
      u32_xor_rotr12 := worldHasFn_of_check s (by b3_lib_name) h21
      u32_add3_xor_rotr16 := worldHasFn_of_check s (by b3_lib_name) h22
      u32_add3_xor_rotr8 := worldHasFn_of_check s (by b3_lib_name) h23
      u32_add_xor_rotr12 := worldHasFn_of_check s (by b3_lib_name) h24
      u32_add_xor_rotr7 := worldHasFn_of_check s (by b3_lib_name) h25
      u64_is_zero := worldHasFn_of_check s (by b3_lib_name) h26
      u64_wrapping_succ := worldHasFn_of_check s (by b3_lib_name) h27
      fields_is_zero := worldHasFn_of_check s (by b3_lib_name) h28
      blake3_iv := worldHasFn_of_check s (by b3_lib_name) h29
      blake3_g_function := worldHasFn_of_check s (by b3_lib_name) h30
      blake3_compress_inner_j := worldHasFn_of_check s (by b3_lib_name) h31
      blake3_permute_state := worldHasFn_of_check s (by b3_lib_name) h32
      blake3_compress_init := worldHasFn_of_check s (by b3_lib_name) h33
      blake3_compress := worldHasFn_of_check s (by b3_lib_name) h34
      blake3_pack_word := worldHasFn_of_check s (by b3_lib_name) h35
      blake3_digest_bytes := worldHasFn_of_check s (by b3_lib_name) h36
      blake3_address_to_fields := worldHasFn_of_check s (by b3_lib_name) h37
      blake3_address_from_fields := worldHasFn_of_check s (by b3_lib_name) h38 }

end Bodies

/-- The full library world contains the compression sub-world. -/
theorem _root_.IxCC.AiurBackend.Blake3Spec.Blake3LibraryWorld.toCompress {F : Type} [Field F]
    [DecidableEq F] {world : World F} (lib : Blake3LibraryWorld world) :
    Blake3CompressWorld world where
  maps := lib.maps
  constDepth_pos := lib.constDepth_pos
  const_bytes := lib.const_bytes
  u8_to_field := lib.u8_to_field
  u8_from_fields := lib.u8_from_fields
  u8_xor := lib.u8_xor
  u8_xor_split4 := lib.u8_xor_split4
  u8_xor_split7 := lib.u8_xor_split7
  u8_xor_check_right := lib.u8_xor_check_right
  u8_xor_split4_check_right := lib.u8_xor_split4_check_right
  u8_xor_split7_check_right := lib.u8_xor_split7_check_right
  u8_join4 := lib.u8_join4
  u8_join7 := lib.u8_join7
  u32_from_bytes := lib.u32_from_bytes
  u32_to_bytes := lib.u32_to_bytes
  u32_compact_field := lib.u32_compact_field
  u32_compact := lib.u32_compact
  u32_from_fields := lib.u32_from_fields
  u32_add := lib.u32_add
  u32_add3 := lib.u32_add3
  u32_xor := lib.u32_xor
  u32_rotr8 := lib.u32_rotr8
  u32_rotr16 := lib.u32_rotr16
  u32_xor_rotr7 := lib.u32_xor_rotr7
  u32_xor_rotr12 := lib.u32_xor_rotr12
  u32_add3_xor_rotr16 := lib.u32_add3_xor_rotr16
  u32_add3_xor_rotr8 := lib.u32_add3_xor_rotr8
  u32_add_xor_rotr12 := lib.u32_add_xor_rotr12
  u32_add_xor_rotr7 := lib.u32_add_xor_rotr7
  u64_is_zero := lib.u64_is_zero
  u64_wrapping_succ := lib.u64_wrapping_succ
  fields_is_zero := lib.fields_is_zero
  blake3_iv := lib.blake3_iv
  blake3_g_function := lib.blake3_g_function
  blake3_compress_inner_j := lib.blake3_compress_inner_j
  blake3_permute_state := lib.blake3_permute_state
  blake3_compress_init := lib.blake3_compress_init
  blake3_compress := lib.blake3_compress
  blake3_pack_word := lib.blake3_pack_word
  blake3_digest_bytes := lib.blake3_digest_bytes
  blake3_address_to_fields := lib.blake3_address_to_fields
  blake3_address_from_fields := lib.blake3_address_from_fields

section Primitives

variable {F : Type} [Field F] [DecidableEq F]
variable {world : World F} (hc : U32.Compatible F) (lib : Blake3CompressWorld world)

private theorem evalExpr_u32WordFields_inv {locals : Environment F Nat} {v : String}
    {w : UInt32} {h h' : Heap F} {r : SourceValue F}
    (lib : Blake3CompressWorld world)
    (hl : locals.find? (·.1 == v) = some (v, wv w))
    (ev : EvalExpr world [] locals (u32WordFieldsExpr v) h r h') : h' = h := by
  have hu8 : ∀ x r' h1 h2, EvalFn world "UInt8::to_field" [x] h1 r' h2 → r' = x ∧ h2 = h1 := by
    intro x r' h1 h2 e
    obtain ⟨_, b⟩ := evalFn_noControl_inv lib.u8_to_field rfl e
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) b
    exact ⟨rfl, rfl⟩
  have hslot : ∀ (k : Nat) (hk : k < 4) (h1 h2 : Heap F) (rv : SourceValue F),
      EvalExpr world [] locals (u8f (.index (.var v) k)) h1 rv h2 → h2 = h1 := by
    intro k hk h1 h2 rv e
    obtain ⟨vi, _, evi, cal⟩ := evalExpr_call1_inv e
    obtain ⟨vt, evt, _⟩ := evalExpr_index_inv evi
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hl evt
    exact (hu8 _ _ _ _ cal).2
  obtain ⟨_, _, _, _, _, _, _, e0, e1, e2, e3, _⟩ := evalExpr_array4_inv ev
  obtain rfl := hslot 0 (by omega) _ _ _ e0
  obtain rfl := hslot 1 (by omega) _ _ _ e1
  obtain rfl := hslot 2 (by omega) _ _ _ e2
  exact hslot 3 (by omega) _ _ _ e3

/-! ### `UInt8` Contracts -/

include lib in
theorem eval_u8_to_field {v r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt8::to_field" [v] h r h') : r = v ∧ h' = h := by
  obtain ⟨_, b⟩ := evalFn_noControl_inv lib.u8_to_field rfl ev
  exact evalExpr_var_eq (by simp) b

include lib in
theorem eval_u8_from_field {v r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt8::from_field" [v] h r h') :
    ∃ b : UInt8, v = bv b ∧ r = bv b ∧ h' = h := by
  obtain ⟨rfl, rfl, x, hx, rfl⟩ := lib.maps.from_field _ _ _ _ ev
  exact ⟨UInt8.ofNat x, (bv_ofNat hx).symm, (bv_ofNat hx).symm, rfl⟩

include lib in
theorem eval_u8_from_field_lit {x : Nat} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt8::from_field" [.field (x : F)] h r h') :
    r = .field (x : F) ∧ h' = h := by
  obtain ⟨rfl, rfl, _, _, _⟩ := lib.maps.from_field _ _ _ _ ev
  exact ⟨rfl, rfl⟩

include lib in
theorem eval_u8_from_fields {v1 v2 r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt8::from_fields" [v1, v2] h r h') :
    ∃ a b : UInt8, v1 = bv a ∧ v2 = bv b ∧ r = .tuple [bv a, bv b] ∧ h' = h := by
  obtain ⟨_, b⟩ := evalFn_noControl_inv lib.u8_from_fields rfl ev
  obtain ⟨_, _, hcall, hret⟩ := evalExpr_let_wildcard_inv b
  obtain ⟨va, vb, _, _, eva, evb, cal⟩ := evalExpr_call2_inv hcall
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eva
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evb
  obtain ⟨_, rfl, a, b', ha, hb, rfl, rfl⟩ := lib.maps.range_pair _ _ _ _ _ cal
  obtain ⟨va', vb', _, eva', evb', rfl⟩ := evalExpr_tuple2_inv hret
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eva'
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evb'
  exact ⟨UInt8.ofNat a, UInt8.ofNat b', (bv_ofNat ha).symm, (bv_ofNat hb).symm,
    by rw [bv_ofNat ha, bv_ofNat hb], rfl⟩

include hc lib in
theorem eval_u8_xor {a b : UInt8} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt8::xor" [bv a, bv b] h r h') :
    r = bv (a ^^^ b) ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.u8_xor rfl ev
  obtain ⟨va, vb, _, _, eva, evb, cal⟩ := evalExpr_call2_inv body
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eva
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evb
  obtain ⟨rfl, a', b', ha', hb', haEq, hbEq, rfl⟩ := lib.maps.raw_xor _ _ _ _ _ cal
  have hae := u32Compat_byte_inj hc (byte_lt a) ha' (Value.field.inj haEq)
  have hbe := u32Compat_byte_inj hc (byte_lt b) hb' (Value.field.inj hbEq)
  subst hae hbe
  refine ⟨?_, rfl⟩
  have hx : (a ^^^ b).toNat = Nat.xor a.toNat b.toNat := UInt8.toNat_xor a b
  simp [bv, hx]

include hc lib in
theorem eval_u8_xor_split4 {a b : UInt8} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt8::xor_split4" [bv a, bv b] h r h') :
    r = .tuple [.field (((a ^^^ b).toNat / 16 : Nat) : F),
                .field ((((a ^^^ b).toNat % 16) * 16 : Nat) : F)] ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.u8_xor_split4 rfl ev
  obtain ⟨va, vb, _, _, eva, evb, cal⟩ := evalExpr_call2_inv body
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eva
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evb
  obtain ⟨rfl, a', b', ha', hb', haEq, hbEq, rfl⟩ := lib.maps.raw_xor_split4 _ _ _ _ _ cal
  have hae := u32Compat_byte_inj hc (byte_lt a) ha' (Value.field.inj haEq)
  have hbe := u32Compat_byte_inj hc (byte_lt b) hb' (Value.field.inj hbEq)
  subst hae hbe
  have hx : (a ^^^ b).toNat = Nat.xor a.toNat b.toNat := UInt8.toNat_xor a b
  simp [hx]

include hc lib in
theorem eval_u8_xor_split7 {a b : UInt8} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt8::xor_split7" [bv a, bv b] h r h') :
    r = .tuple [.field (((a ^^^ b).toNat / 128 : Nat) : F),
                .field ((((a ^^^ b).toNat % 128) * 2 : Nat) : F)] ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.u8_xor_split7 rfl ev
  obtain ⟨va, vb, _, _, eva, evb, cal⟩ := evalExpr_call2_inv body
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eva
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evb
  obtain ⟨rfl, a', b', ha', hb', haEq, hbEq, rfl⟩ := lib.maps.raw_xor_split7 _ _ _ _ _ cal
  have hae := u32Compat_byte_inj hc (byte_lt a) ha' (Value.field.inj haEq)
  have hbe := u32Compat_byte_inj hc (byte_lt b) hb' (Value.field.inj hbEq)
  subst hae hbe
  have hx : (a ^^^ b).toNat = Nat.xor a.toNat b.toNat := UInt8.toNat_xor a b
  simp [hx]

include hc lib in
theorem eval_u8_xor_check_right {a : UInt8} {vb r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt8::xor_check_right" [bv a, vb] h r h') :
    ∃ b : UInt8, vb = bv b ∧ r = .tuple [bv (a ^^^ b), bv b] ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.u8_xor_check_right rfl ev
  obtain ⟨vx, vb', _, evx, evb', rfl⟩ := evalExpr_tuple2_inv body
  obtain ⟨va, vb0, _, _, eva, evb0, cal⟩ := evalExpr_call2_inv evx
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eva
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evb0
  obtain ⟨rfl, a', b', ha', hb', haEq, rfl, rfl⟩ := lib.maps.raw_xor _ _ _ _ _ cal
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evb'
  have hae := u32Compat_byte_inj hc (byte_lt a) ha' (Value.field.inj haEq)
  subst hae
  refine ⟨UInt8.ofNat b', (bv_ofNat hb').symm, ?_, rfl⟩
  have hx : (a ^^^ UInt8.ofNat b').toNat = Nat.xor a.toNat b' := by
    rw [UInt8.toNat_xor, toNat_ofNat_lt hb']; rfl
  simp only [bv, hx, toNat_ofNat_lt hb']

include hc lib in
theorem eval_u8_xor_split4_check_right {a : UInt8} {vb r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt8::xor_split4_check_right" [bv a, vb] h r h') :
    ∃ b : UInt8, vb = bv b ∧
      r = .tuple [.tuple [.field (((a ^^^ b).toNat / 16 : Nat) : F),
                          .field ((((a ^^^ b).toNat % 16) * 16 : Nat) : F)], bv b] ∧
      h' = h := by
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.u8_xor_split4_check_right rfl ev
  obtain ⟨vp, vb', _, evp, evb', rfl⟩ := evalExpr_tuple2_inv body
  obtain ⟨va, vb0, _, _, eva, evb0, cal⟩ := evalExpr_call2_inv evp
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eva
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evb0
  obtain ⟨rfl, a', b', ha', hb', haEq, rfl, rfl⟩ := lib.maps.raw_xor_split4 _ _ _ _ _ cal
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evb'
  have hae := u32Compat_byte_inj hc (byte_lt a) ha' (Value.field.inj haEq)
  subst hae
  refine ⟨UInt8.ofNat b', (bv_ofNat hb').symm, ?_, rfl⟩
  have hx : (a ^^^ UInt8.ofNat b').toNat = Nat.xor a.toNat b' := by
    rw [UInt8.toNat_xor, toNat_ofNat_lt hb']; rfl
  simp only [bv, hx, toNat_ofNat_lt hb']

include hc lib in
theorem eval_u8_xor_split7_check_right {a : UInt8} {vb r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt8::xor_split7_check_right" [bv a, vb] h r h') :
    ∃ b : UInt8, vb = bv b ∧
      r = .tuple [.tuple [.field (((a ^^^ b).toNat / 128 : Nat) : F),
                          .field ((((a ^^^ b).toNat % 128) * 2 : Nat) : F)], bv b] ∧
      h' = h := by
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.u8_xor_split7_check_right rfl ev
  obtain ⟨vp, vb', _, evp, evb', rfl⟩ := evalExpr_tuple2_inv body
  obtain ⟨va, vb0, _, _, eva, evb0, cal⟩ := evalExpr_call2_inv evp
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eva
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evb0
  obtain ⟨rfl, a', b', ha', hb', haEq, rfl, rfl⟩ := lib.maps.raw_xor_split7 _ _ _ _ _ cal
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evb'
  have hae := u32Compat_byte_inj hc (byte_lt a) ha' (Value.field.inj haEq)
  subst hae
  refine ⟨UInt8.ofNat b', (bv_ofNat hb').symm, ?_, rfl⟩
  have hx : (a ^^^ UInt8.ofNat b').toNat = Nat.xor a.toNat b' := by
    rw [UInt8.toNat_xor, toNat_ofNat_lt hb']; rfl
  simp only [bv, hx, toNat_ofNat_lt hb']

include lib in
theorem eval_u8_join4 {x0 x1 y0 y1 : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt8::join4"
      [.tuple [.field x0, .field x1], .tuple [.field y0, .field y1]] h r h') :
    r = .field (x0 + y1) ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.u8_join4 rfl ev
  obtain ⟨vl, vr, _, evl, evr, hop⟩ := evalExpr_binary_inv body
  obtain ⟨vh, evh, prh⟩ := evalExpr_project_inv evl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evh
  obtain rfl := proj_inv (by simp) prh
  obtain ⟨vlo, evlo, prlo⟩ := evalExpr_project_inv evr
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evlo
  obtain rfl := proj_inv (by simp) prlo
  exact ⟨binop_add hop, rfl⟩

include lib in
theorem eval_u8_join7 {x0 x1 y0 y1 : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt8::join7"
      [.tuple [.field x0, .field x1], .tuple [.field y0, .field y1]] h r h') :
    r = .field (x0 + y1) ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.u8_join7 rfl ev
  obtain ⟨vl, vr, _, evl, evr, hop⟩ := evalExpr_binary_inv body
  obtain ⟨vh, evh, prh⟩ := evalExpr_project_inv evl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evh
  obtain rfl := proj_inv (by simp) prh
  obtain ⟨vlo, evlo, prlo⟩ := evalExpr_project_inv evr
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evlo
  obtain rfl := proj_inv (by simp) prlo
  exact ⟨binop_add hop, rfl⟩

/-! ### `UInt32` Contracts -/

include lib in
theorem eval_u32_from_bytes {x r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt32::from_bytes" [x] h r h') : r = x ∧ h' = h := by
  obtain ⟨_, b⟩ := evalFn_noControl_inv lib.u32_from_bytes rfl ev
  exact evalExpr_var_eq (by simp) b

include lib in
theorem eval_u32_to_bytes {x r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt32::to_bytes" [x] h r h') : r = x ∧ h' = h := by
  obtain ⟨_, b⟩ := evalFn_noControl_inv lib.u32_to_bytes rfl ev
  exact evalExpr_var_eq (by simp) b

include lib in
theorem eval_u32_compact_field {x r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt32::compact_field" [x] h r h') : r = x ∧ h' = h := by
  obtain ⟨_, b⟩ := evalFn_noControl_inv lib.u32_compact_field rfl ev
  exact evalExpr_var_eq (by simp) b

include lib in
theorem eval_u32_from_fields {x r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt32::from_fields" [x] h r h') :
    ∃ c0 c1 c2 c3 : UInt8, r = w4 c0 c1 c2 c3 ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.u32_from_fields rfl ev
  obtain ⟨vb0, vb1, _, ev1, k1⟩ := evalExpr_let_tuple2_inv body
  obtain ⟨vr0, vr1, _, _, evr0, evr1, cal1⟩ := evalExpr_call2_inv ev1
  obtain ⟨_, evx0, _⟩ := evalExpr_index_inv evr0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evx0
  obtain ⟨_, evx1, _⟩ := evalExpr_index_inv evr1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evx1
  obtain ⟨c0, c1, _, _, heq1, rfl⟩ := eval_u8_from_fields lib cal1
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at heq1
  obtain ⟨rfl, rfl⟩ := heq1
  obtain ⟨vb2, vb3, _, ev2, k2⟩ := evalExpr_let_tuple2_inv k1
  obtain ⟨vr2, vr3, _, _, evr2, evr3, cal2⟩ := evalExpr_call2_inv ev2
  obtain ⟨_, evx2, _⟩ := evalExpr_index_inv evr2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evx2
  obtain ⟨_, evx3, _⟩ := evalExpr_index_inv evr3
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evx3
  obtain ⟨c2, c3, _, _, heq2, rfl⟩ := eval_u8_from_fields lib cal2
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at heq2
  obtain ⟨rfl, rfl⟩ := heq2
  obtain ⟨u0, u1, u2, u3, _, _, _, e0, e1, e2, e3, rfl⟩ := evalExpr_array4_inv k2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e3
  exact ⟨c0, c1, c2, c3, rfl, rfl⟩

include lib in
theorem eval_u32_compact {b0 b1 b2 b3 : UInt8} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt32::compact" [w4 b0 b1 b2 b3] h r h') :
    r = .field ((Aiur.Library.Blake3.wordOfBytes b0 b1 b2 b3).toNat : F) ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.u32_compact rfl ev
  have hbyte : ∀ (i : Nat) (bi : UInt8) (h1 h2 : Heap F) (rv : SourceValue F),
      projectValue (w4 b0 b1 b2 b3 : SourceValue F) i = .ok (bv bi) →
      EvalExpr world [] [("word", w4 b0 b1 b2 b3)] (u8f (.index (.var "word") i)) h1 rv h2 →
      rv = bv bi ∧ h2 = h1 := by
    intro i bi h1 h2 rv hpr e
    obtain ⟨vi, _, evi, cal⟩ := evalExpr_call1_inv e
    obtain ⟨vt, evt, pr⟩ := evalExpr_index_inv evi
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evt
    obtain rfl := Except.ok.inj (hpr.symm.trans pr)
    exact eval_u8_to_field lib cal
  obtain ⟨va3, vb3, _, eva3, evb3, opAdd3⟩ := evalExpr_binary_inv body
  obtain ⟨va2, vb2, _, eva2, evb2, opAdd2⟩ := evalExpr_binary_inv eva3
  obtain ⟨va1, vb1, _, eva1, evb1, opAdd1⟩ := evalExpr_binary_inv eva2
  obtain ⟨rfl, rfl⟩ := hbyte 0 b0 _ _ _ (proj_w4_0 b0 b1 b2 b3) eva1
  obtain ⟨vc1, vd1, _, evc1, evd1, opMul1⟩ := evalExpr_binary_inv evb1
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evc1
  obtain ⟨rfl, rfl⟩ := hbyte 1 b1 _ _ _ (proj_w4_1 b0 b1 b2 b3) evd1
  obtain rfl := binop_mul opMul1
  obtain rfl := binop_add opAdd1
  obtain ⟨vc2, vd2, _, evc2, evd2, opMul2⟩ := evalExpr_binary_inv evb2
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evc2
  obtain ⟨rfl, rfl⟩ := hbyte 2 b2 _ _ _ (proj_w4_2 b0 b1 b2 b3) evd2
  obtain rfl := binop_mul opMul2
  obtain rfl := binop_add opAdd2
  obtain ⟨vc3, vd3, _, evc3, evd3, opMul3⟩ := evalExpr_binary_inv evb3
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evc3
  obtain ⟨rfl, rfl⟩ := hbyte 3 b3 _ _ _ (proj_w4_3 b0 b1 b2 b3) evd3
  obtain rfl := binop_mul opMul3
  obtain rfl := binop_add opAdd3
  refine ⟨?_, rfl⟩
  rw [Aiur.Library.Blake3.wordOfBytes_toNat]
  congr 1
  simp only [U32.pack]
  push_cast
  ring

include lib in
theorem eval_u32_compact_wv {a : UInt32} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt32::compact" [wv a] h r h') :
    r = .field (a.toNat : F) ∧ h' = h := by
  have h1 := eval_u32_compact lib (b0 := (Blake3.Pure.wordBytes a)[0])
    (b1 := (Blake3.Pure.wordBytes a)[1]) (b2 := (Blake3.Pure.wordBytes a)[2])
    (b3 := (Blake3.Pure.wordBytes a)[3]) ev
  rwa [wv_bytes] at h1

include hc lib in
theorem eval_u32_add {a b : UInt32} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt32::add" [wv a, wv b] h r h') :
    r = wv (a + b) ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.u32_add rfl ev
  obtain ⟨vraw, _, evHint, k1⟩ := evalExpr_let_bind_inv body
  obtain ⟨_, evKey⟩ := evalExpr_hint_inv evHint
  obtain ⟨_, _, _, evKa, evKb, _⟩ := evalExpr_tuple2_inv evKey
  obtain rfl := evalExpr_u32WordFields_inv lib (by simp; rfl) evKa
  obtain rfl := evalExpr_u32WordFields_inv lib (by simp; rfl) evKb
  obtain ⟨vres, _, evRes, k2⟩ := evalExpr_let_bind_inv k1
  obtain ⟨vraw', _, evRaw', calFF⟩ := evalExpr_call1_inv evRes
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evRaw'
  obtain ⟨c0, c1, c2, c3, rfl, rfl⟩ := eval_u32_from_fields lib calFF
  obtain ⟨vcarry, _, evCarry, k3⟩ := evalExpr_let_bind_inv k2
  obtain ⟨vnum, vden, _, evNum, evDen, opDiv⟩ := evalExpr_binary_inv evCarry
  obtain ⟨vsum, vcres, _, evSum, evCres, opSub⟩ := evalExpr_binary_inv evNum
  obtain ⟨vca, vcb, _, evCa, evCb, opAdd⟩ := evalExpr_binary_inv evSum
  obtain ⟨va', _, eva', calCa⟩ := evalExpr_call1_inv evCa
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eva'
  obtain ⟨rfl, rfl⟩ := eval_u32_compact_wv lib calCa
  obtain ⟨vb', _, evb', calCb⟩ := evalExpr_call1_inv evCb
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evb'
  obtain ⟨rfl, rfl⟩ := eval_u32_compact_wv lib calCb
  obtain rfl := binop_add opAdd
  obtain ⟨vr', _, evr', calCr⟩ := evalExpr_call1_inv evCres
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evr'
  obtain ⟨rfl, rfl⟩ := eval_u32_compact lib calCr
  obtain rfl := binop_sub opSub
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evDen
  have hbase : (4294967296 : F) ≠ 0 := by
    simpa [U32.base] using U32.base_ne_zero hc
  obtain rfl := binop_div hbase opDiv
  obtain ⟨_, _, evAss, k4⟩ := evalExpr_let_wildcard_inv k3
  obtain ⟨vl, vr, _, evl, evr, heq, _⟩ := evalExpr_assertEq_inv evAss
  obtain ⟨vc1, vc2, _, evc1, evc2, opMul⟩ := evalExpr_binary_inv evl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evc1
  obtain ⟨vc3, v1, _, evc3, ev1, opSub1⟩ := evalExpr_binary_inv evc2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evc3
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ev1
  obtain rfl := binop_sub opSub1
  obtain rfl := binop_mul opMul
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evr
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) k4
  refine ⟨?_, rfl⟩
  have hchk := Value.field.inj heq
  have key := (U32.add_words_check_iff hc (word_lt a) (word_lt b)
    (word_lt (Aiur.Library.Blake3.wordOfBytes c0 c1 c2 c3))).1
    (by simpa [U32.base] using hchk)
  apply w4_eq_wv
  rw [key, UInt32.toNat_add]
  rfl

include hc lib in
theorem eval_u32_add3 {a b c : UInt32} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt32::add3" [wv a, wv b, wv c] h r h') :
    r = wv (a + b + c) ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.u32_add3 rfl ev
  obtain ⟨vraw, _, evHint, k1⟩ := evalExpr_let_bind_inv body
  obtain ⟨_, evKey⟩ := evalExpr_hint_inv evHint
  cases evKey with
  | tuple hargs =>
    cases hargs with | cons evKa t1 =>
    cases t1 with | cons evKb t2 =>
    cases t2 with | cons evKc t3 =>
    cases t3
    obtain rfl := evalExpr_u32WordFields_inv lib (by simp; rfl) evKa
    obtain rfl := evalExpr_u32WordFields_inv lib (by simp; rfl) evKb
    obtain rfl := evalExpr_u32WordFields_inv lib (by simp; rfl) evKc
    obtain ⟨vres, _, evRes, k2⟩ := evalExpr_let_bind_inv k1
    obtain ⟨vraw', _, evRaw', calFF⟩ := evalExpr_call1_inv evRes
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evRaw'
    obtain ⟨c0, c1, c2, c3, rfl, rfl⟩ := eval_u32_from_fields lib calFF
    obtain ⟨vcarry, _, evCarry, k3⟩ := evalExpr_let_bind_inv k2
    obtain ⟨vnum, vden, _, evNum, evDen, opDiv⟩ := evalExpr_binary_inv evCarry
    obtain ⟨vsum3, vcres, _, evSum3, evCres, opSub⟩ := evalExpr_binary_inv evNum
    obtain ⟨vsum2, vcc, _, evSum2, evCc, opAdd2⟩ := evalExpr_binary_inv evSum3
    obtain ⟨vca, vcb, _, evCa, evCb, opAdd1⟩ := evalExpr_binary_inv evSum2
    obtain ⟨va', _, eva', calCa⟩ := evalExpr_call1_inv evCa
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eva'
    obtain ⟨rfl, rfl⟩ := eval_u32_compact_wv lib calCa
    obtain ⟨vb', _, evb', calCb⟩ := evalExpr_call1_inv evCb
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evb'
    obtain ⟨rfl, rfl⟩ := eval_u32_compact_wv lib calCb
    obtain rfl := binop_add opAdd1
    obtain ⟨vc', _, evc', calCc⟩ := evalExpr_call1_inv evCc
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evc'
    obtain ⟨rfl, rfl⟩ := eval_u32_compact_wv lib calCc
    obtain rfl := binop_add opAdd2
    obtain ⟨vr', _, evr', calCr⟩ := evalExpr_call1_inv evCres
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evr'
    obtain ⟨rfl, rfl⟩ := eval_u32_compact lib calCr
    obtain rfl := binop_sub opSub
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evDen
    have hbase : (4294967296 : F) ≠ 0 := by
      simpa [U32.base] using U32.base_ne_zero hc
    obtain rfl := binop_div hbase opDiv
    obtain ⟨_, _, evAss, k4⟩ := evalExpr_let_wildcard_inv k3
    obtain ⟨vl, vr, _, evl, evr, heq, _⟩ := evalExpr_assertEq_inv evAss
    obtain ⟨vp1, vp2, _, evp1, evp2, opMul2⟩ := evalExpr_binary_inv evl
    obtain ⟨vc1, vc2, _, evc1, evc2, opMul1⟩ := evalExpr_binary_inv evp1
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evc1
    obtain ⟨vc3, v1, _, evc3, ev1, opSub1⟩ := evalExpr_binary_inv evc2
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evc3
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ev1
    obtain rfl := binop_sub opSub1
    obtain rfl := binop_mul opMul1
    obtain ⟨vc4, v2, _, evc4, ev2, opSub2⟩ := evalExpr_binary_inv evp2
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evc4
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ev2
    obtain rfl := binop_sub opSub2
    obtain rfl := binop_mul opMul2
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evr
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) k4
    refine ⟨?_, rfl⟩
    have hchk := Value.field.inj heq
    have key := (U32.add3_words_check_iff hc (word_lt a) (word_lt b) (word_lt c)
      (word_lt (Aiur.Library.Blake3.wordOfBytes c0 c1 c2 c3))).1
      (by simpa [U32.base] using hchk)
    apply w4_eq_wv
    rw [key, UInt32.toNat_add, UInt32.toNat_add]
    simp only [U32.base]
    omega

include hc lib in
theorem eval_u32_xor_w4 {a0 a1 a2 a3 b0 b1 b2 b3 : UInt8} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt32::xor" [w4 a0 a1 a2 a3, w4 b0 b1 b2 b3] h r h') :
    r = w4 (a0 ^^^ b0) (a1 ^^^ b1) (a2 ^^^ b2) (a3 ^^^ b3) ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.u32_xor rfl ev
  have hstep : ∀ (i : Nat) (ai bi : UInt8) (h1 h2 : Heap F) (rv : SourceValue F),
      projectValue (w4 a0 a1 a2 a3 : SourceValue F) i = .ok (bv ai) →
      projectValue (w4 b0 b1 b2 b3 : SourceValue F) i = .ok (bv bi) →
      EvalExpr world [] [("a", w4 a0 a1 a2 a3), ("b", w4 b0 b1 b2 b3)]
        (.call "UInt8::xor" (some []) [.index (.var "a") i, .index (.var "b") i]) h1 rv h2 →
      rv = bv (ai ^^^ bi) ∧ h2 = h1 := by
    intro i ai bi h1 h2 rv hpa hpb e
    obtain ⟨va, vb, _, _, eva, evb, cal⟩ := evalExpr_call2_inv e
    obtain ⟨vta, evta, pra⟩ := evalExpr_index_inv eva
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evta
    obtain rfl := Except.ok.inj (hpa.symm.trans pra)
    obtain ⟨vtb, evtb, prb⟩ := evalExpr_index_inv evb
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evtb
    obtain rfl := Except.ok.inj (hpb.symm.trans prb)
    exact eval_u8_xor hc lib cal
  obtain ⟨v0, v1, v2, v3, _, _, _, e0, e1, e2, e3, rfl⟩ := evalExpr_array4_inv body
  obtain ⟨rfl, rfl⟩ := hstep 0 a0 b0 _ _ _ (proj_w4_0 _ _ _ _) (proj_w4_0 _ _ _ _) e0
  obtain ⟨rfl, rfl⟩ := hstep 1 a1 b1 _ _ _ (proj_w4_1 _ _ _ _) (proj_w4_1 _ _ _ _) e1
  obtain ⟨rfl, rfl⟩ := hstep 2 a2 b2 _ _ _ (proj_w4_2 _ _ _ _) (proj_w4_2 _ _ _ _) e2
  obtain ⟨rfl, rfl⟩ := hstep 3 a3 b3 _ _ _ (proj_w4_3 _ _ _ _) (proj_w4_3 _ _ _ _) e3
  exact ⟨rfl, rfl⟩

include hc lib in
theorem eval_u32_xor {a b : UInt32} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt32::xor" [wv a, wv b] h r h') :
    r = wv (a ^^^ b) ∧ h' = h := by
  obtain ⟨rfl, rfl⟩ := eval_u32_xor_w4 hc lib ev
  refine ⟨?_, rfl⟩
  rw [← wv_wordOfBytes, ← Aiur.Library.Blake3.xor_spec, wv_bytes, wv_bytes]

include lib in
theorem eval_u32_rotr8 {a : UInt32} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt32::rotr8" [wv a] h r h') :
    r = wv (Blake3.Pure.rotateRight a 8) ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.u32_rotr8 rfl ev
  obtain ⟨v0, v1, v2, v3, _, _, _, e0, e1, e2, e3, rfl⟩ := evalExpr_array4_inv body
  obtain ⟨vt0, evt0, pr0⟩ := evalExpr_index_inv e0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evt0
  obtain rfl := Except.ok.inj ((proj_w4_1 _ _ _ _).symm.trans pr0)
  obtain ⟨vt1, evt1, pr1⟩ := evalExpr_index_inv e1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evt1
  obtain rfl := Except.ok.inj ((proj_w4_2 _ _ _ _).symm.trans pr1)
  obtain ⟨vt2, evt2, pr2⟩ := evalExpr_index_inv e2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evt2
  obtain rfl := Except.ok.inj ((proj_w4_3 _ _ _ _).symm.trans pr2)
  obtain ⟨vt3, evt3, pr3⟩ := evalExpr_index_inv e3
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evt3
  obtain rfl := Except.ok.inj ((proj_w4_0 _ _ _ _).symm.trans pr3)
  refine ⟨?_, rfl⟩
  conv_rhs => rw [← wv_bytes a]
  rw [Aiur.Library.Blake3.rotr8_spec, wv_wordOfBytes]
  rfl

include lib in
theorem eval_u32_rotr16 {a : UInt32} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt32::rotr16" [wv a] h r h') :
    r = wv (Blake3.Pure.rotateRight a 16) ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.u32_rotr16 rfl ev
  obtain ⟨v0, v1, v2, v3, _, _, _, e0, e1, e2, e3, rfl⟩ := evalExpr_array4_inv body
  obtain ⟨vt0, evt0, pr0⟩ := evalExpr_index_inv e0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evt0
  obtain rfl := Except.ok.inj ((proj_w4_2 _ _ _ _).symm.trans pr0)
  obtain ⟨vt1, evt1, pr1⟩ := evalExpr_index_inv e1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evt1
  obtain rfl := Except.ok.inj ((proj_w4_3 _ _ _ _).symm.trans pr1)
  obtain ⟨vt2, evt2, pr2⟩ := evalExpr_index_inv e2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evt2
  obtain rfl := Except.ok.inj ((proj_w4_0 _ _ _ _).symm.trans pr2)
  obtain ⟨vt3, evt3, pr3⟩ := evalExpr_index_inv e3
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evt3
  obtain rfl := Except.ok.inj ((proj_w4_1 _ _ _ _).symm.trans pr3)
  refine ⟨?_, rfl⟩
  conv_rhs => rw [← wv_bytes a]
  rw [Aiur.Library.Blake3.rotr16_spec, wv_wordOfBytes]
  rfl

include hc lib in
theorem eval_u32_xor_rotr12 {a b : UInt32} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt32::xor_rotr12" [wv a, wv b] h r h') :
    r = wv (Blake3.Pure.rotateRight (a ^^^ b) 12) ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.u32_xor_rotr12 rfl ev
  have hsp : ∀ {locals : Environment F Nat} (i : Nat) (ai bi : UInt8) (h1 h2 : Heap F)
      (rv : SourceValue F),
      locals.find? (·.1 == "a") = some ("a", wv a) →
      locals.find? (·.1 == "b") = some ("b", wv b) →
      projectValue (wv a : SourceValue F) i = .ok (bv ai) →
      projectValue (wv b : SourceValue F) i = .ok (bv bi) →
      EvalExpr world [] locals
        (.call "UInt8::xor_split4" (some []) [.index (.var "a") i, .index (.var "b") i]) h1 rv h2 →
      rv = .tuple [.field (((ai ^^^ bi).toNat / 16 : Nat) : F),
                   .field ((((ai ^^^ bi).toNat % 16) * 16 : Nat) : F)] ∧ h2 = h1 := by
    intro locals i ai bi h1 h2 rv hla hlb hpa hpb e
    obtain ⟨va, vb, _, _, eva, evb, cal⟩ := evalExpr_call2_inv e
    obtain ⟨vta, evta, pra⟩ := evalExpr_index_inv eva
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hla evta
    obtain rfl := Except.ok.inj (hpa.symm.trans pra)
    obtain ⟨vtb, evtb, prb⟩ := evalExpr_index_inv evb
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlb evtb
    obtain rfl := Except.ok.inj (hpb.symm.trans prb)
    exact eval_u8_xor_split4 hc lib cal
  obtain ⟨vp0, _, evp0, k1⟩ := evalExpr_let_bind_inv body
  obtain ⟨rfl, rfl⟩ := hsp 0 _ _ _ _ _ (by simp) (by simp) (proj_w4_0 _ _ _ _) (proj_w4_0 _ _ _ _) evp0
  obtain ⟨vp1, _, evp1, k2⟩ := evalExpr_let_bind_inv k1
  obtain ⟨rfl, rfl⟩ := hsp 1 _ _ _ _ _ (by simp) (by simp) (proj_w4_1 _ _ _ _) (proj_w4_1 _ _ _ _) evp1
  obtain ⟨vp2, _, evp2, k3⟩ := evalExpr_let_bind_inv k2
  obtain ⟨rfl, rfl⟩ := hsp 2 _ _ _ _ _ (by simp) (by simp) (proj_w4_2 _ _ _ _) (proj_w4_2 _ _ _ _) evp2
  obtain ⟨vp3, _, evp3, k4⟩ := evalExpr_let_bind_inv k3
  obtain ⟨rfl, rfl⟩ := hsp 3 _ _ _ _ _ (by simp) (by simp) (proj_w4_3 _ _ _ _) (proj_w4_3 _ _ _ _) evp3
  obtain ⟨v0, v1, v2, v3, _, _, _, e0, e1, e2, e3, rfl⟩ := evalExpr_array4_inv k4
  have hj : ∀ {locals : Environment F Nat} {n1 n2 : String} {x0 x1 y0 y1 : F}
      {h1 h2 : Heap F} {rv : SourceValue F},
      locals.find? (·.1 == n1) = some (n1, .tuple [.field x0, .field x1]) →
      locals.find? (·.1 == n2) = some (n2, .tuple [.field y0, .field y1]) →
      EvalExpr world [] locals (.call "UInt8::join4" (some []) [.var n1, .var n2]) h1 rv h2 →
      rv = .field (x0 + y1) ∧ h2 = h1 := by
    intro locals n1 n2 x0 x1 y0 y1 h1 h2 rv hl1 hl2 e
    obtain ⟨v1, v2, _, _, ev1, ev2, cal⟩ := evalExpr_call2_inv e
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hl1 ev1
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hl2 ev2
    exact eval_u8_join4 lib cal
  obtain ⟨rfl, rfl⟩ := hj (by simp; exact ⟨rfl, rfl⟩) (by simp; exact ⟨rfl, rfl⟩) e0
  obtain ⟨rfl, rfl⟩ := hj (by simp; exact ⟨rfl, rfl⟩) (by simp; exact ⟨rfl, rfl⟩) e1
  obtain ⟨rfl, rfl⟩ := hj (by simp; exact ⟨rfl, rfl⟩) (by simp; exact ⟨rfl, rfl⟩) e2
  obtain ⟨rfl, rfl⟩ := hj (by simp; exact ⟨rfl, rfl⟩) (by simp; exact ⟨rfl, rfl⟩) e3
  refine ⟨?_, rfl⟩
  have hspec := Aiur.Library.Blake3.xor_rotr12_spec (Blake3.Pure.wordBytes a)[0]
    (Blake3.Pure.wordBytes a)[1] (Blake3.Pure.wordBytes a)[2] (Blake3.Pure.wordBytes a)[3]
    (Blake3.Pure.wordBytes b)[0] (Blake3.Pure.wordBytes b)[1] (Blake3.Pure.wordBytes b)[2]
    (Blake3.Pure.wordBytes b)[3]
  simp only [wv_bytes] at hspec
  rw [hspec, wv_wordOfBytes]
  simp only [w4, bv]
  congr 1
  simp only [List.cons.injEq, Value.field.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [toNat_ofNat_lt (U32.joined_nibbles_lt (byte_lt _) (byte_lt _))]
    simp only [UInt8.toNat_xor]
    push_cast; ring

include hc lib in
theorem eval_u32_xor_rotr7 {a b : UInt32} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt32::xor_rotr7" [wv a, wv b] h r h') :
    r = wv (Blake3.Pure.rotateRight (a ^^^ b) 7) ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.u32_xor_rotr7 rfl ev
  have hsp : ∀ {locals : Environment F Nat} (i : Nat) (ai bi : UInt8) (h1 h2 : Heap F)
      (rv : SourceValue F),
      locals.find? (·.1 == "a") = some ("a", wv a) →
      locals.find? (·.1 == "b") = some ("b", wv b) →
      projectValue (wv a : SourceValue F) i = .ok (bv ai) →
      projectValue (wv b : SourceValue F) i = .ok (bv bi) →
      EvalExpr world [] locals
        (.call "UInt8::xor_split7" (some []) [.index (.var "a") i, .index (.var "b") i]) h1 rv h2 →
      rv = .tuple [.field (((ai ^^^ bi).toNat / 128 : Nat) : F),
                   .field ((((ai ^^^ bi).toNat % 128) * 2 : Nat) : F)] ∧ h2 = h1 := by
    intro locals i ai bi h1 h2 rv hla hlb hpa hpb e
    obtain ⟨va, vb, _, _, eva, evb, cal⟩ := evalExpr_call2_inv e
    obtain ⟨vta, evta, pra⟩ := evalExpr_index_inv eva
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hla evta
    obtain rfl := Except.ok.inj (hpa.symm.trans pra)
    obtain ⟨vtb, evtb, prb⟩ := evalExpr_index_inv evb
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlb evtb
    obtain rfl := Except.ok.inj (hpb.symm.trans prb)
    exact eval_u8_xor_split7 hc lib cal
  obtain ⟨vp0, _, evp0, k1⟩ := evalExpr_let_bind_inv body
  obtain ⟨rfl, rfl⟩ := hsp 0 _ _ _ _ _ (by simp) (by simp) (proj_w4_0 _ _ _ _) (proj_w4_0 _ _ _ _) evp0
  obtain ⟨vp1, _, evp1, k2⟩ := evalExpr_let_bind_inv k1
  obtain ⟨rfl, rfl⟩ := hsp 1 _ _ _ _ _ (by simp) (by simp) (proj_w4_1 _ _ _ _) (proj_w4_1 _ _ _ _) evp1
  obtain ⟨vp2, _, evp2, k3⟩ := evalExpr_let_bind_inv k2
  obtain ⟨rfl, rfl⟩ := hsp 2 _ _ _ _ _ (by simp) (by simp) (proj_w4_2 _ _ _ _) (proj_w4_2 _ _ _ _) evp2
  obtain ⟨vp3, _, evp3, k4⟩ := evalExpr_let_bind_inv k3
  obtain ⟨rfl, rfl⟩ := hsp 3 _ _ _ _ _ (by simp) (by simp) (proj_w4_3 _ _ _ _) (proj_w4_3 _ _ _ _) evp3
  obtain ⟨v0, v1, v2, v3, _, _, _, e0, e1, e2, e3, rfl⟩ := evalExpr_array4_inv k4
  have hj : ∀ {locals : Environment F Nat} {n1 n2 : String} {x0 x1 y0 y1 : F}
      {h1 h2 : Heap F} {rv : SourceValue F},
      locals.find? (·.1 == n1) = some (n1, .tuple [.field x0, .field x1]) →
      locals.find? (·.1 == n2) = some (n2, .tuple [.field y0, .field y1]) →
      EvalExpr world [] locals (.call "UInt8::join7" (some []) [.var n1, .var n2]) h1 rv h2 →
      rv = .field (x0 + y1) ∧ h2 = h1 := by
    intro locals n1 n2 x0 x1 y0 y1 h1 h2 rv hl1 hl2 e
    obtain ⟨v1, v2, _, _, ev1, ev2, cal⟩ := evalExpr_call2_inv e
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hl1 ev1
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hl2 ev2
    exact eval_u8_join7 lib cal
  obtain ⟨rfl, rfl⟩ := hj (by simp; exact ⟨rfl, rfl⟩) (by simp; exact ⟨rfl, rfl⟩) e0
  obtain ⟨rfl, rfl⟩ := hj (by simp; exact ⟨rfl, rfl⟩) (by simp; exact ⟨rfl, rfl⟩) e1
  obtain ⟨rfl, rfl⟩ := hj (by simp; exact ⟨rfl, rfl⟩) (by simp; exact ⟨rfl, rfl⟩) e2
  obtain ⟨rfl, rfl⟩ := hj (by simp; exact ⟨rfl, rfl⟩) (by simp; exact ⟨rfl, rfl⟩) e3
  refine ⟨?_, rfl⟩
  have hspec := Aiur.Library.Blake3.xor_rotr7_spec (Blake3.Pure.wordBytes a)[0]
    (Blake3.Pure.wordBytes a)[1] (Blake3.Pure.wordBytes a)[2] (Blake3.Pure.wordBytes a)[3]
    (Blake3.Pure.wordBytes b)[0] (Blake3.Pure.wordBytes b)[1] (Blake3.Pure.wordBytes b)[2]
    (Blake3.Pure.wordBytes b)[3]
  simp only [wv_bytes] at hspec
  rw [hspec, wv_wordOfBytes]
  simp only [w4, bv]
  congr 1
  simp only [List.cons.injEq, Value.field.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [toNat_ofNat_lt (U32.joined_seven_bits_lt (byte_lt _) (byte_lt _))]
    simp only [UInt8.toNat_xor]
    push_cast; ring

include hc lib in
private theorem evalExpr_u32Add3XorRotr_inv {a b c d : UInt32} {o0 o1 o2 o3 : String}
    {r : SourceValue F} {h h' : Heap F}
    (ev : EvalExpr world [] [("a", wv a), ("b", wv b), ("c", wv c), ("d", wv d)]
      (u32Add3XorRotrBody o0 o1 o2 o3) h r h') :
    ∃ (r0 r1 r2 r3 : UInt8) (locals : Environment F Nat) (vr : SourceValue F),
      Aiur.Library.Blake3.wordOfBytes r0 r1 r2 r3 = a + b + c ∧
      r = .tuple [wv (a + b + c), vr] ∧
      locals.find? (·.1 == "x0") = some ("x0", bv ((Blake3.Pure.wordBytes d)[0] ^^^ r0)) ∧
      locals.find? (·.1 == "x1") = some ("x1", bv ((Blake3.Pure.wordBytes d)[1] ^^^ r1)) ∧
      locals.find? (·.1 == "x2") = some ("x2", bv ((Blake3.Pure.wordBytes d)[2] ^^^ r2)) ∧
      locals.find? (·.1 == "x3") = some ("x3", bv ((Blake3.Pure.wordBytes d)[3] ^^^ r3)) ∧
      EvalExpr world [] locals (.array [.var o0, .var o1, .var o2, .var o3]) h vr h' := by
  obtain ⟨vraw, _, evHint, k1⟩ := evalExpr_let_bind_inv ev
  obtain ⟨_, evKey⟩ := evalExpr_hint_inv evHint
  cases evKey with
  | tuple hargs =>
    cases hargs with | cons evKa t1 =>
    cases t1 with | cons evKb t2 =>
    cases t2 with | cons evKc t3 =>
    cases t3
    obtain rfl := evalExpr_u32WordFields_inv lib (by simp; rfl) evKa
    obtain rfl := evalExpr_u32WordFields_inv lib (by simp; rfl) evKb
    obtain rfl := evalExpr_u32WordFields_inv lib (by simp; rfl) evKc
    have hstep : ∀ {locals : Environment F Nat} (i : Nat) (di : UInt8)
        {h1 h2 : Heap F} {rv : SourceValue F},
        locals.find? (·.1 == "d") = some ("d", wv d) →
        locals.find? (·.1 == "raw") = some ("raw", vraw) →
        projectValue (wv d : SourceValue F) i = .ok (bv di) →
        EvalExpr world [] locals
          (.call "UInt8::xor_check_right" (some []) [.index (.var "d") i, .index (.var "raw") i])
          h1 rv h2 →
        ∃ ri : UInt8, rv = .tuple [bv (di ^^^ ri), bv ri] ∧ h2 = h1 := by
      intro locals i di h1 h2 rv hld hlraw hpd e
      obtain ⟨vd, vr', _, _, evd, evr', cal⟩ := evalExpr_call2_inv e
      obtain ⟨vtd, evtd, prd⟩ := evalExpr_index_inv evd
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hld evtd
      obtain rfl := Except.ok.inj (hpd.symm.trans prd)
      obtain ⟨vtr, evtr, _⟩ := evalExpr_index_inv evr'
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlraw evtr
      obtain ⟨ri, _, hres, rfl⟩ := eval_u8_xor_check_right hc lib cal
      exact ⟨ri, hres, rfl⟩
    obtain ⟨vx0, vr0, _, evx0, k2⟩ := evalExpr_let_tuple2_inv k1
    obtain ⟨r0, he0, rfl⟩ := hstep 0 _ (by simp) (by simp) (proj_w4_0 _ _ _ _) evx0
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he0
    obtain ⟨rfl, rfl⟩ := he0
    obtain ⟨vx1, vr1, _, evx1, k3⟩ := evalExpr_let_tuple2_inv k2
    obtain ⟨r1, he1, rfl⟩ := hstep 1 _ (by simp) (by simp) (proj_w4_1 _ _ _ _) evx1
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he1
    obtain ⟨rfl, rfl⟩ := he1
    obtain ⟨vx2, vr2, _, evx2, k4⟩ := evalExpr_let_tuple2_inv k3
    obtain ⟨r2, he2, rfl⟩ := hstep 2 _ (by simp) (by simp) (proj_w4_2 _ _ _ _) evx2
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he2
    obtain ⟨rfl, rfl⟩ := he2
    obtain ⟨vx3, vr3, _, evx3, k5⟩ := evalExpr_let_tuple2_inv k4
    obtain ⟨r3, he3, rfl⟩ := hstep 3 _ (by simp) (by simp) (proj_w4_3 _ _ _ _) evx3
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he3
    obtain ⟨rfl, rfl⟩ := he3
    obtain ⟨vres, _, evRes, k6⟩ := evalExpr_let_bind_inv k5
    obtain ⟨u0, u1, u2, u3, _, _, _, e0, e1, e2, e3, rfl⟩ := evalExpr_array4_inv evRes
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e0
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e1
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e2
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e3
    obtain ⟨vcarry, _, evCarry, k7⟩ := evalExpr_let_bind_inv k6
    obtain ⟨vnum, vden, _, evNum, evDen, opDiv⟩ := evalExpr_binary_inv evCarry
    obtain ⟨vsum3, vcres, _, evSum3, evCres, opSub⟩ := evalExpr_binary_inv evNum
    obtain ⟨vsum2, vcc, _, evSum2, evCc, opAdd2⟩ := evalExpr_binary_inv evSum3
    obtain ⟨vca, vcb, _, evCa, evCb, opAdd1⟩ := evalExpr_binary_inv evSum2
    obtain ⟨va', _, eva', calCa⟩ := evalExpr_call1_inv evCa
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eva'
    obtain ⟨rfl, rfl⟩ := eval_u32_compact_wv lib calCa
    obtain ⟨vb', _, evb', calCb⟩ := evalExpr_call1_inv evCb
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evb'
    obtain ⟨rfl, rfl⟩ := eval_u32_compact_wv lib calCb
    obtain rfl := binop_add opAdd1
    obtain ⟨vc', _, evc', calCc⟩ := evalExpr_call1_inv evCc
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evc'
    obtain ⟨rfl, rfl⟩ := eval_u32_compact_wv lib calCc
    obtain rfl := binop_add opAdd2
    obtain ⟨vr', _, evr', calCr⟩ := evalExpr_call1_inv evCres
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evr'
    obtain ⟨rfl, rfl⟩ := eval_u32_compact lib calCr
    obtain rfl := binop_sub opSub
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evDen
    have hbase : (4294967296 : F) ≠ 0 := by
      simpa [U32.base] using U32.base_ne_zero hc
    obtain rfl := binop_div hbase opDiv
    obtain ⟨_, _, evAss, k8⟩ := evalExpr_let_wildcard_inv k7
    obtain ⟨vl, vr, _, evl, evr, heq, _⟩ := evalExpr_assertEq_inv evAss
    obtain ⟨vp1, vp2, _, evp1, evp2, opMul2⟩ := evalExpr_binary_inv evl
    obtain ⟨vc1, vc2, _, evc1, evc2, opMul1⟩ := evalExpr_binary_inv evp1
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evc1
    obtain ⟨vc3, v1, _, evc3, evLit1, opSub1⟩ := evalExpr_binary_inv evc2
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evc3
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evLit1
    obtain rfl := binop_sub opSub1
    obtain rfl := binop_mul opMul1
    obtain ⟨vc4, v2, _, evc4, evLit2, opSub2⟩ := evalExpr_binary_inv evp2
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evc4
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evLit2
    obtain rfl := binop_sub opSub2
    obtain rfl := binop_mul opMul2
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evr
    have hchk := Value.field.inj heq
    have key := (U32.add3_words_check_iff hc (word_lt a) (word_lt b) (word_lt c)
      (word_lt (Aiur.Library.Blake3.wordOfBytes r0 r1 r2 r3))).1
      (by simpa [U32.base] using hchk)
    have hresEq : Aiur.Library.Blake3.wordOfBytes r0 r1 r2 r3 = a + b + c := by
      apply UInt32.ext
      rw [key, UInt32.toNat_add, UInt32.toNat_add]
      simp only [U32.base]
      omega
    obtain ⟨vo1, vo2, _, evo1, evo2, rfl⟩ := evalExpr_tuple2_inv k8
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evo1
    refine ⟨r0, r1, r2, r3, _, vo2, hresEq, ?_, by simp, by simp,
      by simp, by simp, evo2⟩
    have hw4 : w4 (F := F) r0 r1 r2 r3 = wv (a + b + c) := by
      rw [← wv_wordOfBytes, hresEq]
    exact congrArg (fun x => Value.tuple [x, vo2]) hw4

include hc lib in
theorem eval_u32_add3_xor_rotr16 {a b c d : UInt32} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt32::add3_xor_rotr16" [wv a, wv b, wv c, wv d] h r h') :
    r = .tuple [wv (a + b + c), wv (Blake3.Pure.rotateRight (d ^^^ (a + b + c)) 16)] ∧
      h' = h := by
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.u32_add3_xor_rotr16 rfl ev
  obtain ⟨r0, r1, r2, r3, _, _, hresEq, rfl, hx0, hx1, hx2, hx3, evArr⟩ :=
    evalExpr_u32Add3XorRotr_inv hc lib body
  obtain ⟨v0, v1, v2, v3, _, _, _, e0, e1, e2, e3, rfl⟩ := evalExpr_array4_inv evArr
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hx2 e0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hx3 e1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hx0 e2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hx1 e3
  refine ⟨?_, rfl⟩
  have hrot : w4 (F := F) ((Blake3.Pure.wordBytes d)[2] ^^^ r2)
      ((Blake3.Pure.wordBytes d)[3] ^^^ r3)
      ((Blake3.Pure.wordBytes d)[0] ^^^ r0)
      ((Blake3.Pure.wordBytes d)[1] ^^^ r1) =
      wv (Blake3.Pure.rotateRight (d ^^^ (a + b + c)) 16) := by
    rw [← wv_wordOfBytes, ← Aiur.Library.Blake3.rotr16_spec, ← Aiur.Library.Blake3.xor_spec,
      wv_bytes, hresEq]
  exact congrArg (fun x => Value.tuple [wv (a + b + c), x]) hrot

include hc lib in
theorem eval_u32_add3_xor_rotr8 {a b c d : UInt32} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt32::add3_xor_rotr8" [wv a, wv b, wv c, wv d] h r h') :
    r = .tuple [wv (a + b + c), wv (Blake3.Pure.rotateRight (d ^^^ (a + b + c)) 8)] ∧
      h' = h := by
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.u32_add3_xor_rotr8 rfl ev
  obtain ⟨r0, r1, r2, r3, _, _, hresEq, rfl, hx0, hx1, hx2, hx3, evArr⟩ :=
    evalExpr_u32Add3XorRotr_inv hc lib body
  obtain ⟨v0, v1, v2, v3, _, _, _, e0, e1, e2, e3, rfl⟩ := evalExpr_array4_inv evArr
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hx1 e0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hx2 e1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hx3 e2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hx0 e3
  refine ⟨?_, rfl⟩
  have hrot : w4 (F := F) ((Blake3.Pure.wordBytes d)[1] ^^^ r1)
      ((Blake3.Pure.wordBytes d)[2] ^^^ r2)
      ((Blake3.Pure.wordBytes d)[3] ^^^ r3)
      ((Blake3.Pure.wordBytes d)[0] ^^^ r0) =
      wv (Blake3.Pure.rotateRight (d ^^^ (a + b + c)) 8) := by
    rw [← wv_wordOfBytes, ← Aiur.Library.Blake3.rotr8_spec, ← Aiur.Library.Blake3.xor_spec,
      wv_bytes, hresEq]
  exact congrArg (fun x => Value.tuple [wv (a + b + c), x]) hrot

include hc lib in
theorem eval_u32_add_xor_rotr12 {c d b : UInt32} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt32::add_xor_rotr12" [wv c, wv d, wv b] h r h') :
    r = .tuple [wv (c + d), wv (Blake3.Pure.rotateRight (b ^^^ (c + d)) 12)] ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.u32_add_xor_rotr12 rfl ev
  obtain ⟨vraw, _, evHint, k1⟩ := evalExpr_let_bind_inv body
  obtain ⟨_, evKey⟩ := evalExpr_hint_inv evHint
  obtain ⟨_, _, _, evKc, evKd, _⟩ := evalExpr_tuple2_inv evKey
  obtain rfl := evalExpr_u32WordFields_inv lib (by simp; rfl) evKc
  obtain rfl := evalExpr_u32WordFields_inv lib (by simp; rfl) evKd
  have hstep : ∀ {locals : Environment F Nat} (i : Nat) (bi : UInt8)
      {h1 h2 : Heap F} {rv : SourceValue F},
      locals.find? (·.1 == "b") = some ("b", wv b) →
      locals.find? (·.1 == "raw") = some ("raw", vraw) →
      projectValue (wv b : SourceValue F) i = .ok (bv bi) →
      EvalExpr world [] locals
        (.call "UInt8::xor_split4_check_right" (some []) [.index (.var "b") i, .index (.var "raw") i])
        h1 rv h2 →
      ∃ ri : UInt8,
        rv = .tuple [.tuple [.field (((bi ^^^ ri).toNat / 16 : Nat) : F),
                             .field ((((bi ^^^ ri).toNat % 16) * 16 : Nat) : F)], bv ri] ∧
        h2 = h1 := by
    intro locals i bi h1 h2 rv hlb hlraw hpb e
    obtain ⟨vb, vr', _, _, evb, evr', cal⟩ := evalExpr_call2_inv e
    obtain ⟨vtb, evtb, prb⟩ := evalExpr_index_inv evb
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlb evtb
    obtain rfl := Except.ok.inj (hpb.symm.trans prb)
    obtain ⟨vtr, evtr, _⟩ := evalExpr_index_inv evr'
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlraw evtr
    obtain ⟨ri, _, hres, rfl⟩ := eval_u8_xor_split4_check_right hc lib cal
    exact ⟨ri, hres, rfl⟩
  obtain ⟨vp0, vr0, _, evp0, k2⟩ := evalExpr_let_tuple2_inv k1
  obtain ⟨r0, he0, rfl⟩ := hstep 0 _ (by simp) (by simp) (proj_w4_0 _ _ _ _) evp0
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he0
  obtain ⟨rfl, rfl⟩ := he0
  obtain ⟨vp1, vr1, _, evp1, k3⟩ := evalExpr_let_tuple2_inv k2
  obtain ⟨r1, he1, rfl⟩ := hstep 1 _ (by simp) (by simp) (proj_w4_1 _ _ _ _) evp1
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he1
  obtain ⟨rfl, rfl⟩ := he1
  obtain ⟨vp2, vr2, _, evp2, k4⟩ := evalExpr_let_tuple2_inv k3
  obtain ⟨r2, he2, rfl⟩ := hstep 2 _ (by simp) (by simp) (proj_w4_2 _ _ _ _) evp2
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he2
  obtain ⟨rfl, rfl⟩ := he2
  obtain ⟨vp3, vr3, _, evp3, k5⟩ := evalExpr_let_tuple2_inv k4
  obtain ⟨r3, he3, rfl⟩ := hstep 3 _ (by simp) (by simp) (proj_w4_3 _ _ _ _) evp3
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he3
  obtain ⟨rfl, rfl⟩ := he3
  obtain ⟨vres, _, evRes, k6⟩ := evalExpr_let_bind_inv k5
  obtain ⟨u0, u1, u2, u3, _, _, _, e0, e1, e2, e3, rfl⟩ := evalExpr_array4_inv evRes
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e3
  obtain ⟨vcarry, _, evCarry, k7⟩ := evalExpr_let_bind_inv k6
  obtain ⟨vnum, vden, _, evNum, evDen, opDiv⟩ := evalExpr_binary_inv evCarry
  obtain ⟨vsum, vcres, _, evSum, evCres, opSub⟩ := evalExpr_binary_inv evNum
  obtain ⟨vcc, vcd, _, evCc, evCd, opAdd⟩ := evalExpr_binary_inv evSum
  obtain ⟨vc', _, evc', calCc⟩ := evalExpr_call1_inv evCc
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evc'
  obtain ⟨rfl, rfl⟩ := eval_u32_compact_wv lib calCc
  obtain ⟨vd', _, evd', calCd⟩ := evalExpr_call1_inv evCd
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evd'
  obtain ⟨rfl, rfl⟩ := eval_u32_compact_wv lib calCd
  obtain rfl := binop_add opAdd
  obtain ⟨vr', _, evr', calCr⟩ := evalExpr_call1_inv evCres
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evr'
  obtain ⟨rfl, rfl⟩ := eval_u32_compact lib calCr
  obtain rfl := binop_sub opSub
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evDen
  have hbase : (4294967296 : F) ≠ 0 := by
    simpa [U32.base] using U32.base_ne_zero hc
  obtain rfl := binop_div hbase opDiv
  obtain ⟨_, _, evAss, k8⟩ := evalExpr_let_wildcard_inv k7
  obtain ⟨vl, vr, _, evl, evr, heq, _⟩ := evalExpr_assertEq_inv evAss
  obtain ⟨vc1, vc2, _, evc1, evc2, opMul⟩ := evalExpr_binary_inv evl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evc1
  obtain ⟨vc3, v1, _, evc3, evLit1, opSub1⟩ := evalExpr_binary_inv evc2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evc3
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evLit1
  obtain rfl := binop_sub opSub1
  obtain rfl := binop_mul opMul
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evr
  have hchk := Value.field.inj heq
  have key := (U32.add_words_check_iff hc (word_lt c) (word_lt d)
    (word_lt (Aiur.Library.Blake3.wordOfBytes r0 r1 r2 r3))).1
    (by simpa [U32.base] using hchk)
  have hresEq : Aiur.Library.Blake3.wordOfBytes r0 r1 r2 r3 = c + d := by
    apply UInt32.ext
    rw [key, UInt32.toNat_add]
    rfl
  obtain ⟨vo1, vo2, _, evo1, evo2, rfl⟩ := evalExpr_tuple2_inv k8
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evo1
  obtain ⟨w0, w1, w2, w3, _, _, _, ew0, ew1, ew2, ew3, rfl⟩ := evalExpr_array4_inv evo2
  have hj : ∀ {locals : Environment F Nat} {n1 n2 : String} {x0 x1 y0 y1 : F}
      {h1 h2 : Heap F} {rv : SourceValue F},
      locals.find? (·.1 == n1) = some (n1, .tuple [.field x0, .field x1]) →
      locals.find? (·.1 == n2) = some (n2, .tuple [.field y0, .field y1]) →
      EvalExpr world [] locals (.call "UInt8::join4" (some []) [.var n1, .var n2]) h1 rv h2 →
      rv = .field (x0 + y1) ∧ h2 = h1 := by
    intro locals n1 n2 x0 x1 y0 y1 h1 h2 rv hl1 hl2 e
    obtain ⟨v1, v2, _, _, ev1, ev2, cal⟩ := evalExpr_call2_inv e
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hl1 ev1
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hl2 ev2
    exact eval_u8_join4 lib cal
  obtain ⟨rfl, rfl⟩ := hj (by simp; exact ⟨rfl, rfl⟩) (by simp; exact ⟨rfl, rfl⟩) ew0
  obtain ⟨rfl, rfl⟩ := hj (by simp; exact ⟨rfl, rfl⟩) (by simp; exact ⟨rfl, rfl⟩) ew1
  obtain ⟨rfl, rfl⟩ := hj (by simp; exact ⟨rfl, rfl⟩) (by simp; exact ⟨rfl, rfl⟩) ew2
  obtain ⟨rfl, rfl⟩ := hj (by simp; exact ⟨rfl, rfl⟩) (by simp; exact ⟨rfl, rfl⟩) ew3
  refine ⟨?_, rfl⟩
  have hw4 : w4 (F := F) r0 r1 r2 r3 = wv (c + d) := by
    rw [← wv_wordOfBytes, hresEq]
  have hspec := Aiur.Library.Blake3.xor_rotr12_spec (Blake3.Pure.wordBytes b)[0]
    (Blake3.Pure.wordBytes b)[1] (Blake3.Pure.wordBytes b)[2] (Blake3.Pure.wordBytes b)[3]
    r0 r1 r2 r3
  rw [wv_bytes, hresEq] at hspec
  rw [hspec, wv_wordOfBytes]
  refine congrArg₂ (fun x y => Value.tuple [x, y]) hw4 ?_
  simp only [w4, bv]
  congr 1
  simp only [List.cons.injEq, Value.field.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [toNat_ofNat_lt (U32.joined_nibbles_lt (byte_lt _) (byte_lt _))]
    simp only [UInt8.toNat_xor]
    push_cast; ring

include hc lib in
theorem eval_u32_add_xor_rotr7 {c d b : UInt32} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt32::add_xor_rotr7" [wv c, wv d, wv b] h r h') :
    r = .tuple [wv (c + d), wv (Blake3.Pure.rotateRight (b ^^^ (c + d)) 7)] ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.u32_add_xor_rotr7 rfl ev
  obtain ⟨vraw, _, evHint, k1⟩ := evalExpr_let_bind_inv body
  obtain ⟨_, evKey⟩ := evalExpr_hint_inv evHint
  obtain ⟨_, _, _, evKc, evKd, _⟩ := evalExpr_tuple2_inv evKey
  obtain rfl := evalExpr_u32WordFields_inv lib (by simp; rfl) evKc
  obtain rfl := evalExpr_u32WordFields_inv lib (by simp; rfl) evKd
  have hstep : ∀ {locals : Environment F Nat} (i : Nat) (bi : UInt8)
      {h1 h2 : Heap F} {rv : SourceValue F},
      locals.find? (·.1 == "b") = some ("b", wv b) →
      locals.find? (·.1 == "raw") = some ("raw", vraw) →
      projectValue (wv b : SourceValue F) i = .ok (bv bi) →
      EvalExpr world [] locals
        (.call "UInt8::xor_split7_check_right" (some []) [.index (.var "b") i, .index (.var "raw") i])
        h1 rv h2 →
      ∃ ri : UInt8,
        rv = .tuple [.tuple [.field (((bi ^^^ ri).toNat / 128 : Nat) : F),
                             .field ((((bi ^^^ ri).toNat % 128) * 2 : Nat) : F)], bv ri] ∧
        h2 = h1 := by
    intro locals i bi h1 h2 rv hlb hlraw hpb e
    obtain ⟨vb, vr', _, _, evb, evr', cal⟩ := evalExpr_call2_inv e
    obtain ⟨vtb, evtb, prb⟩ := evalExpr_index_inv evb
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlb evtb
    obtain rfl := Except.ok.inj (hpb.symm.trans prb)
    obtain ⟨vtr, evtr, _⟩ := evalExpr_index_inv evr'
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlraw evtr
    obtain ⟨ri, _, hres, rfl⟩ := eval_u8_xor_split7_check_right hc lib cal
    exact ⟨ri, hres, rfl⟩
  obtain ⟨vp0, vr0, _, evp0, k2⟩ := evalExpr_let_tuple2_inv k1
  obtain ⟨r0, he0, rfl⟩ := hstep 0 _ (by simp) (by simp) (proj_w4_0 _ _ _ _) evp0
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he0
  obtain ⟨rfl, rfl⟩ := he0
  obtain ⟨vp1, vr1, _, evp1, k3⟩ := evalExpr_let_tuple2_inv k2
  obtain ⟨r1, he1, rfl⟩ := hstep 1 _ (by simp) (by simp) (proj_w4_1 _ _ _ _) evp1
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he1
  obtain ⟨rfl, rfl⟩ := he1
  obtain ⟨vp2, vr2, _, evp2, k4⟩ := evalExpr_let_tuple2_inv k3
  obtain ⟨r2, he2, rfl⟩ := hstep 2 _ (by simp) (by simp) (proj_w4_2 _ _ _ _) evp2
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he2
  obtain ⟨rfl, rfl⟩ := he2
  obtain ⟨vp3, vr3, _, evp3, k5⟩ := evalExpr_let_tuple2_inv k4
  obtain ⟨r3, he3, rfl⟩ := hstep 3 _ (by simp) (by simp) (proj_w4_3 _ _ _ _) evp3
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he3
  obtain ⟨rfl, rfl⟩ := he3
  obtain ⟨vres, _, evRes, k6⟩ := evalExpr_let_bind_inv k5
  obtain ⟨u0, u1, u2, u3, _, _, _, e0, e1, e2, e3, rfl⟩ := evalExpr_array4_inv evRes
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e3
  obtain ⟨vcarry, _, evCarry, k7⟩ := evalExpr_let_bind_inv k6
  obtain ⟨vnum, vden, _, evNum, evDen, opDiv⟩ := evalExpr_binary_inv evCarry
  obtain ⟨vsum, vcres, _, evSum, evCres, opSub⟩ := evalExpr_binary_inv evNum
  obtain ⟨vcc, vcd, _, evCc, evCd, opAdd⟩ := evalExpr_binary_inv evSum
  obtain ⟨vc', _, evc', calCc⟩ := evalExpr_call1_inv evCc
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evc'
  obtain ⟨rfl, rfl⟩ := eval_u32_compact_wv lib calCc
  obtain ⟨vd', _, evd', calCd⟩ := evalExpr_call1_inv evCd
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evd'
  obtain ⟨rfl, rfl⟩ := eval_u32_compact_wv lib calCd
  obtain rfl := binop_add opAdd
  obtain ⟨vr', _, evr', calCr⟩ := evalExpr_call1_inv evCres
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evr'
  obtain ⟨rfl, rfl⟩ := eval_u32_compact lib calCr
  obtain rfl := binop_sub opSub
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evDen
  have hbase : (4294967296 : F) ≠ 0 := by
    simpa [U32.base] using U32.base_ne_zero hc
  obtain rfl := binop_div hbase opDiv
  obtain ⟨_, _, evAss, k8⟩ := evalExpr_let_wildcard_inv k7
  obtain ⟨vl, vr, _, evl, evr, heq, _⟩ := evalExpr_assertEq_inv evAss
  obtain ⟨vc1, vc2, _, evc1, evc2, opMul⟩ := evalExpr_binary_inv evl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evc1
  obtain ⟨vc3, v1, _, evc3, evLit1, opSub1⟩ := evalExpr_binary_inv evc2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evc3
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evLit1
  obtain rfl := binop_sub opSub1
  obtain rfl := binop_mul opMul
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evr
  have hchk := Value.field.inj heq
  have key := (U32.add_words_check_iff hc (word_lt c) (word_lt d)
    (word_lt (Aiur.Library.Blake3.wordOfBytes r0 r1 r2 r3))).1
    (by simpa [U32.base] using hchk)
  have hresEq : Aiur.Library.Blake3.wordOfBytes r0 r1 r2 r3 = c + d := by
    apply UInt32.ext
    rw [key, UInt32.toNat_add]
    rfl
  obtain ⟨vo1, vo2, _, evo1, evo2, rfl⟩ := evalExpr_tuple2_inv k8
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evo1
  obtain ⟨w0, w1, w2, w3, _, _, _, ew0, ew1, ew2, ew3, rfl⟩ := evalExpr_array4_inv evo2
  have hj : ∀ {locals : Environment F Nat} {n1 n2 : String} {x0 x1 y0 y1 : F}
      {h1 h2 : Heap F} {rv : SourceValue F},
      locals.find? (·.1 == n1) = some (n1, .tuple [.field x0, .field x1]) →
      locals.find? (·.1 == n2) = some (n2, .tuple [.field y0, .field y1]) →
      EvalExpr world [] locals (.call "UInt8::join7" (some []) [.var n1, .var n2]) h1 rv h2 →
      rv = .field (x0 + y1) ∧ h2 = h1 := by
    intro locals n1 n2 x0 x1 y0 y1 h1 h2 rv hl1 hl2 e
    obtain ⟨v1, v2, _, _, ev1, ev2, cal⟩ := evalExpr_call2_inv e
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hl1 ev1
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hl2 ev2
    exact eval_u8_join7 lib cal
  obtain ⟨rfl, rfl⟩ := hj (by simp; exact ⟨rfl, rfl⟩) (by simp; exact ⟨rfl, rfl⟩) ew0
  obtain ⟨rfl, rfl⟩ := hj (by simp; exact ⟨rfl, rfl⟩) (by simp; exact ⟨rfl, rfl⟩) ew1
  obtain ⟨rfl, rfl⟩ := hj (by simp; exact ⟨rfl, rfl⟩) (by simp; exact ⟨rfl, rfl⟩) ew2
  obtain ⟨rfl, rfl⟩ := hj (by simp; exact ⟨rfl, rfl⟩) (by simp; exact ⟨rfl, rfl⟩) ew3
  refine ⟨?_, rfl⟩
  have hw4 : w4 (F := F) r0 r1 r2 r3 = wv (c + d) := by
    rw [← wv_wordOfBytes, hresEq]
  have hspec := Aiur.Library.Blake3.xor_rotr7_spec (Blake3.Pure.wordBytes b)[0]
    (Blake3.Pure.wordBytes b)[1] (Blake3.Pure.wordBytes b)[2] (Blake3.Pure.wordBytes b)[3]
    r0 r1 r2 r3
  rw [wv_bytes, hresEq] at hspec
  rw [hspec, wv_wordOfBytes]
  refine congrArg₂ (fun x y => Value.tuple [x, y]) hw4 ?_
  simp only [w4, bv]
  congr 1
  simp only [List.cons.injEq, Value.field.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [toNat_ofNat_lt (U32.joined_seven_bits_lt (byte_lt _) (byte_lt _))]
    simp only [UInt8.toNat_xor]
    push_cast; ring

/-! ### `Fields` and `UInt64` Contracts -/

include lib in
theorem eval_fields_is_zero_field {x : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "Fields::is_zero" [.field x] h r h') :
    r = .field (if x = 0 then 1 else 0) ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.fields_is_zero rfl ev
  obtain ⟨v, hm, evx, hbr⟩ := evalExpr_match_lit_wild_inv body
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evx
  rcases hbr with ⟨heq, hb1⟩ | ⟨hne, hb2⟩
  · have hx : x = 0 := Value.field.inj heq
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hb1
    exact ⟨by simp [hx], rfl⟩
  · have hx : x ≠ 0 := fun e => hne (by rw [e])
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hb2
    exact ⟨by simp [hx], rfl⟩

include hc lib in
theorem eval_fields_is_zero {n : Nat} (hn : n < 1024) {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "Fields::is_zero" [.field (n : F)] h r h') :
    r = .field (if n = 0 then 1 else 0) ∧ h' = h := by
  obtain ⟨rfl, rfl⟩ := eval_fields_is_zero_field lib ev
  have hiff : ((n : F) = 0) ↔ n = 0 :=
    ⟨fun h => u32Compat_small_inj hc hn (by omega) (by simpa using h), fun h => by simp [h]⟩
  exact ⟨by simp [hiff], rfl⟩

/-- Matching a byte against `UInt8::BYTE_0` succeeds iff the byte is `0`. -/
theorem match_byte0_bv (hc : U32.Compatible F) (lib : Blake3CompressWorld world)
    (h : Heap F) (b : UInt8) :
    world.matchPattern [] h (.global "UInt8::BYTE_0" (some .field)) (bv b) =
      .ok (if b = 0 then some [] else none) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp lib.constDepth_pos)
  have hcb : world.constant "UInt8::BYTE_0" .field = .ok (.literal 0) := by
    have h0 := lib.const_bytes 0 (by decide)
    have hnm : s!"UInt8::BYTE_{(0 : Nat)}" = "UInt8::BYTE_0" := rfl
    rw [hnm, Nat.cast_zero] at h0
    exact h0
  unfold World.matchPattern
  rw [hd, matchPatternWith]
  simp only [Generic.Ty.subst, hcb, bind, Except.bind]
  rw [matchPatternWith]
  simp only [Aiur.Pattern.bindings, bv, pure, Except.pure, Except.ok.injEq]
  by_cases hb : b = 0
  · subst hb; simp
  · have hne : ¬ ((0 : F) = (b.toNat : F)) := by
      intro heq
      apply hb
      exact UInt8.ext (u32Compat_byte_inj hc (byte_lt b) (by decide) (by simpa using heq.symm))
    simp [hb, hne]

omit [DecidableEq F] in
private theorem matchListWith_byte0 {α : Type*}
    {f : α → SourceValue F → Except EvalError (Option (Environment F Nat))}
    (hf : ∀ a (b : UInt8), f a (bv b) = .ok (if b = 0 then some [] else none)) :
    ∀ (xs : List α) (bs : List UInt8), xs.length = bs.length →
      matchListWith f xs (bs.map bv) = .ok (if bs.all (· == 0) then some [] else none)
  | [], [], _ => rfl
  | x :: xs, b :: bs, hlen => by
    simp only [List.map_cons, matchListWith, hf, bind, Except.bind, pure, Except.pure, List.all_cons]
    by_cases hb : b = 0
    · subst hb
      simp only [↓reduceIte, beq_self_eq_true, Bool.true_and,
        matchListWith_byte0 hf xs bs (Nat.succ.inj hlen)]
      split_ifs <;> rfl
    · have hbf : (b == 0) = false := beq_false_of_ne hb
      simp [hb, hbf]

/-- Matching `u64v c` against `[UInt8::BYTE_0; 8]` succeeds iff `c = 0`. -/
theorem match_zeros8_u64v (hc : U32.Compatible F) (lib : Blake3CompressWorld world)
    (h : Heap F) (c : UInt64) :
    world.matchPattern [] h
        (.array (List.replicate 8 (.global "UInt8::BYTE_0" (some .field)))) (u64v c) =
      .ok (if c = 0 then some [] else none) := by
  let bs : List UInt8 := (List.range 8).map (u64b c)
  have hu64 : (u64v c : SourceValue F) = .tuple (bs.map bv) := by
    rw [u64v_eq]; rfl
  have hc0_iff : c = 0 ↔ bs.all (· == 0) = true := by
    simp only [bs, List.all_eq_true, List.mem_map, List.mem_range, forall_exists_index,
      and_imp, forall_apply_eq_imp_iff₂, beq_iff_eq]
    constructor
    · rintro rfl j _; simp [u64b]
    · intro hall
      have hp := u64_pack c
      rw [hall 0 (by omega), hall 1 (by omega), hall 2 (by omega), hall 3 (by omega),
          hall 4 (by omega), hall 5 (by omega), hall 6 (by omega), hall 7 (by omega)] at hp
      exact UInt64.toNat_inj.mp (by rw [← hp]; rfl)
  rw [hu64]
  change matchPatternWith world.constant world.constDepth [] h
    (.array (List.replicate 8 (.global "UInt8::BYTE_0" (some .field)))) (.tuple (bs.map bv)) = _
  rw [matchPatternWith]
  have hbslen : bs.length = 8 := by simp [bs]
  simp only [List.length_replicate, List.length_map, hbslen, bne_self_eq_false,
    Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]
  rw [matchListWith_byte0 (fun p b => by
    have hp : p.val = .global "UInt8::BYTE_0" (some .field) := List.eq_of_mem_replicate p.property
    rw [hp]; exact match_byte0_bv hc lib h b) _ _ (by simp [hbslen])]
  by_cases h0 : c = 0
  · simp [h0, hc0_iff.mp h0]
  · have hne : ¬ (bs.all (· == 0) = true) := fun h' => h0 (hc0_iff.mpr h')
    simp [h0, hne]

include hc lib in
theorem eval_u64_is_zero {c : UInt64} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt64::is_zero" [u64v c] h r h') :
    r = .field (if c = 0 then 1 else 0) ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.u64_is_zero rfl ev
  obtain ⟨v, hm, bs, armBody, evx, hsel, hbr⟩ := evalExpr_match_inv body
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evx
  rcases selectArm_cons_inv hsel with ⟨hmt, rfl⟩ | ⟨hnm, hsel2⟩
  · rw [match_zeros8_u64v hc lib] at hmt
    by_cases hc0 : c = 0
    · subst hc0
      simp only [↓reduceIte, Except.ok.injEq, Option.some.injEq] at hmt
      subst hmt
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hbr
      exact ⟨by simp, rfl⟩
    · simp [hc0] at hmt
  · rw [match_zeros8_u64v hc lib] at hnm
    have hc0 : c ≠ 0 := by intro e; subst e; simp at hnm
    rcases selectArm_cons_inv hsel2 with ⟨hmt2, rfl⟩ | ⟨_, hsel3⟩
    · simp only [World.matchPattern, matchPatternWith, pure, Except.pure, Except.ok.injEq,
        Option.some.injEq] at hmt2
      subst hmt2
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hbr
      exact ⟨by simp [hc0], rfl⟩
    · exact False.elim (selectArm_nil_inv hsel3)

omit [DecidableEq F] in
private theorem u64v_succ (c : UInt64) {r0 r1 r2 r3 r4 r5 r6 r7 : Nat}
    (hr : U64.wrappingSuccBytes (u64b c 0).toNat (u64b c 1).toNat (u64b c 2).toNat
      (u64b c 3).toNat (u64b c 4).toNat (u64b c 5).toNat (u64b c 6).toNat (u64b c 7).toNat =
      (r0, r1, r2, r3, r4, r5, r6, r7)) :
    (u64v (c + 1) : SourceValue F) = .tuple
      [.field (r0 : F), .field (r1 : F), .field (r2 : F), .field (r3 : F),
       .field (r4 : F), .field (r5 : F), .field (r6 : F), .field (r7 : F)] := by
  have sound := U64.wrapping_succ_sound (byte_lt (u64b c 0)) (byte_lt (u64b c 1))
    (byte_lt (u64b c 2)) (byte_lt (u64b c 3)) (byte_lt (u64b c 4)) (byte_lt (u64b c 5))
    (byte_lt (u64b c 6)) (byte_lt (u64b c 7))
  rw [hr] at sound
  simp only at sound
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, hp⟩ := sound
  rw [u64_pack] at hp
  have hs : (c + 1).toNat = U64.pack r0 r1 r2 r3 r4 r5 r6 r7 := by
    rw [hp]; simp [UInt64.toNat_add, U64.base]
  have hd : ∀ (k : Nat), (u64b (c + 1) k).toNat =
      (U64.pack r0 r1 r2 r3 r4 r5 r6 r7) / 256 ^ k % 256 := fun k => by rw [u64b_toNat, hs]
  have d0 : (u64b (c + 1) 0).toNat = r0 := by rw [hd 0]; unfold U64.pack; omega
  have d1 : (u64b (c + 1) 1).toNat = r1 := by rw [hd 1]; unfold U64.pack; omega
  have d2 : (u64b (c + 1) 2).toNat = r2 := by rw [hd 2]; unfold U64.pack; omega
  have d3 : (u64b (c + 1) 3).toNat = r3 := by rw [hd 3]; unfold U64.pack; omega
  have d4 : (u64b (c + 1) 4).toNat = r4 := by rw [hd 4]; unfold U64.pack; omega
  have d5 : (u64b (c + 1) 5).toNat = r5 := by rw [hd 5]; unfold U64.pack; omega
  have d6 : (u64b (c + 1) 6).toNat = r6 := by rw [hd 6]; unfold U64.pack; omega
  have d7 : (u64b (c + 1) 7).toNat = r7 := by rw [hd 7]; unfold U64.pack; omega
  rw [u64v_eq]
  simp only [bv, d0, d1, d2, d3, d4, d5, d6, d7]

omit [DecidableEq F] in
private theorem hasNoControl_wrappingSuccArm (i : Nat) :
    hasNoControl (wrappingSuccArm (F := F) i) = true := by
  simp only [wrappingSuccArm, hasNoControl, hasNoControlList_iff, List.mem_map]
  rintro _ ⟨j, _, rfl⟩
  split_ifs <;> rfl

omit [DecidableEq F] in
private theorem hasNoControl_wrappingSuccMatch :
    ∀ k, hasNoControl (wrappingSuccMatch (F := F) k) = true
  | 0 => rfl
  | k + 1 => by
    simp only [wrappingSuccMatch, u8f, hasNoControl, hasNoControlList, hasNoControlArms,
      Bool.and_eq_true, Bool.and_true, true_and]
    exact ⟨hasNoControl_wrappingSuccMatch k, hasNoControl_wrappingSuccArm _⟩

private theorem evalExpr_wrappingSuccArm_inv (lib : Blake3CompressWorld world)
    {locals : Environment F Nat} (c : UInt64)
    (hloc : ∀ j < 8, locals.find? (·.1 == s!"b{j}") = some (s!"b{j}", bv (u64b c j)))
    (i : Nat) (hi : i < 8) {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (wrappingSuccArm i) h r h') :
    r = .tuple ((List.range 8).map fun j =>
      if j < i then (.field (0 : F) : SourceValue F)
      else if j = i then .field (((u64b c i).toNat + 1 : Nat) : F)
      else bv (u64b c j)) ∧ h' = h := by
  unfold wrappingSuccArm at ev
  refine evalExpr_array_map_inv (List.range 8) ?_ ev
  intro j hj h1 rv h2 ej
  have hjlt : j < 8 := List.mem_range.mp hj
  by_cases hlt : j < i
  · simp only [hlt, ↓reduceIte] at ej ⊢
    simpa using evalExpr_global_literal_inv (lib.const_bytes 0 (by decide)) ej
  · by_cases heq : j = i
    · subst heq
      simp only [hlt, ↓reduceIte, beq_self_eq_true] at ej
      simp only [hlt, ↓reduceIte]
      obtain ⟨va, _, eva, calFF⟩ := evalExpr_call1_inv ej
      obtain ⟨vl, vr, _, evl, evr, opAdd⟩ := evalExpr_binary_inv eva
      obtain ⟨vb, _, evb, calTF⟩ := evalExpr_call1_inv evl
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (hloc j hjlt) evb
      obtain ⟨rfl, rfl⟩ := eval_u8_to_field lib calTF
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evr
      obtain rfl := binop_add opAdd
      have hcast : ((u64b c j).toNat : F) + 1 = (((u64b c j).toNat + 1 : Nat) : F) := by push_cast; ring
      rw [hcast] at calFF
      exact eval_u8_from_field_lit lib calFF
    · have hbeq : (j == i) = false := beq_false_of_ne heq
      simp only [hlt, hbeq, ↓reduceIte, Bool.false_eq_true] at ej
      simp only [hlt, heq, ↓reduceIte]
      exact evalExpr_var_eq (hloc j hjlt) ej

private theorem evalExpr_wrappingSuccStep_inv (hc : U32.Compatible F)
    (lib : Blake3CompressWorld world) {locals : Environment F Nat} (c : UInt64)
    (hloc : ∀ j < 8, locals.find? (·.1 == s!"b{j}") = some (s!"b{j}", bv (u64b c j)))
    {k : Nat} (hk : k < 8) {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (wrappingSuccMatch (k + 1)) h r h') :
    let idx := 8 - (k + 1)
    ((u64b c idx).toNat = 255 ∧ EvalExpr world [] locals (wrappingSuccMatch k) h r h') ∨
    ((u64b c idx).toNat ≠ 255 ∧
      r = .tuple ((List.range 8).map fun j =>
        if j < idx then (.field (0 : F) : SourceValue F)
        else if j = idx then .field (((u64b c idx).toNat + 1 : Nat) : F)
        else bv (u64b c j)) ∧ h' = h) := by
  simp only [wrappingSuccMatch] at ev
  obtain ⟨v, hm, evScr, hbr⟩ := evalExpr_match_lit_wild_inv ev
  obtain ⟨vb, _, evb, calTF⟩ := evalExpr_call1_inv evScr
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (hloc (8 - (k + 1)) (by omega)) evb
  obtain ⟨rfl, rfl⟩ := eval_u8_to_field lib calTF
  rcases hbr with ⟨heq, hb1⟩ | ⟨hne, hb2⟩
  · have h255 : (u64b c (8 - (k + 1))).toNat = 255 :=
      u32Compat_byte_inj hc (byte_lt _) (by omega) (by simpa using Value.field.inj heq)
    exact .inl ⟨h255, hb1⟩
  · have hne255 : (u64b c (8 - (k + 1))).toNat ≠ 255 := by
      intro e; apply hne; rw [bv, e]; simp
    obtain ⟨rfl, rfl⟩ := evalExpr_wrappingSuccArm_inv lib c hloc (8 - (k + 1)) (by omega) hb2
    exact .inr ⟨hne255, rfl, rfl⟩

include hc lib in
theorem eval_u64_wrapping_succ {c : UInt64} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt64::wrapping_succ" [u64v c] h r h') :
    r = u64v (c + 1) ∧ h' = h := by
  have hnc : hasNoControl (u64WrappingSuccBody (F := F)) = true := by
    simp [u64WrappingSuccBody, hasNoControl, hasNoControl_wrappingSuccMatch]
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.u64_wrapping_succ hnc ev
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, _, evb, k0⟩ := evalExpr_let_array8_inv body
  obtain ⟨hveq, rfl⟩ := evalExpr_var_eq (by simp; rfl) evb
  rw [u64v_eq] at hveq
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hveq
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hveq
  have hloc : ∀ j < 8,
      ([("b0", bv (u64b c 0)), ("b1", bv (u64b c 1)), ("b2", bv (u64b c 2)),
        ("b3", bv (u64b c 3)), ("b4", bv (u64b c 4)), ("b5", bv (u64b c 5)),
        ("b6", bv (u64b c 6)), ("b7", bv (u64b c 7)),
        ("bytes", u64v c)] : Environment F Nat).find? (·.1 == s!"b{j}") =
      some (s!"b{j}", bv (u64b c j)) := by
    intro j hj; interval_cases j <;> rfl
  rcases evalExpr_wrappingSuccStep_inv hc lib c hloc (k := 7) (by omega) k0 with ⟨e0, k1⟩ | ⟨ne0, rfl, rfl⟩
  · rcases evalExpr_wrappingSuccStep_inv hc lib c hloc (k := 6) (by omega) k1 with ⟨e1, k2⟩ | ⟨ne1, rfl, rfl⟩
    · rcases evalExpr_wrappingSuccStep_inv hc lib c hloc (k := 5) (by omega) k2 with ⟨e2, k3⟩ | ⟨ne2, rfl, rfl⟩
      · rcases evalExpr_wrappingSuccStep_inv hc lib c hloc (k := 4) (by omega) k3 with ⟨e3, k4⟩ | ⟨ne3, rfl, rfl⟩
        · rcases evalExpr_wrappingSuccStep_inv hc lib c hloc (k := 3) (by omega) k4 with ⟨e4, k5⟩ | ⟨ne4, rfl, rfl⟩
          · rcases evalExpr_wrappingSuccStep_inv hc lib c hloc (k := 2) (by omega) k5 with ⟨e5, k6⟩ | ⟨ne5, rfl, rfl⟩
            · rcases evalExpr_wrappingSuccStep_inv hc lib c hloc (k := 1) (by omega) k6 with ⟨e6, k7⟩ | ⟨ne6, rfl, rfl⟩
              · rcases evalExpr_wrappingSuccStep_inv hc lib c hloc (k := 0) (by omega) k7 with ⟨e7, k8⟩ | ⟨ne7, rfl, rfl⟩
                · obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, _, _, _, _, _, _, _,
                    g0, g1, g2, g3, g4, g5, g6, g7, rfl⟩ := evalExpr_array8_inv k8
                  obtain ⟨rfl, rfl⟩ := evalExpr_global_literal_inv (lib.const_bytes 0 (by decide)) g0
                  obtain ⟨rfl, rfl⟩ := evalExpr_global_literal_inv (lib.const_bytes 0 (by decide)) g1
                  obtain ⟨rfl, rfl⟩ := evalExpr_global_literal_inv (lib.const_bytes 0 (by decide)) g2
                  obtain ⟨rfl, rfl⟩ := evalExpr_global_literal_inv (lib.const_bytes 0 (by decide)) g3
                  obtain ⟨rfl, rfl⟩ := evalExpr_global_literal_inv (lib.const_bytes 0 (by decide)) g4
                  obtain ⟨rfl, rfl⟩ := evalExpr_global_literal_inv (lib.const_bytes 0 (by decide)) g5
                  obtain ⟨rfl, rfl⟩ := evalExpr_global_literal_inv (lib.const_bytes 0 (by decide)) g6
                  obtain ⟨rfl, rfl⟩ := evalExpr_global_literal_inv (lib.const_bytes 0 (by decide)) g7
                  refine ⟨?_, rfl⟩
                  rw [u64v_succ c (r0 := 0) (r1 := 0) (r2 := 0) (r3 := 0) (r4 := 0) (r5 := 0)
                    (r6 := 0) (r7 := 0) (by simp [U64.wrappingSuccBytes, e0, e1, e2, e3, e4, e5, e6, e7])]
                · refine ⟨?_, rfl⟩
                  rw [u64v_succ c (r0 := 0) (r1 := 0) (r2 := 0) (r3 := 0) (r4 := 0) (r5 := 0)
                    (r6 := 0) (r7 := (u64b c 7).toNat + 1)
                    (by simp [U64.wrappingSuccBytes, e0, e1, e2, e3, e4, e5, e6, ne7])]
                  simp [List.range_succ, bv]
              · refine ⟨?_, rfl⟩
                rw [u64v_succ c (r0 := 0) (r1 := 0) (r2 := 0) (r3 := 0) (r4 := 0) (r5 := 0)
                  (r6 := (u64b c 6).toNat + 1) (r7 := (u64b c 7).toNat)
                  (by simp [U64.wrappingSuccBytes, e0, e1, e2, e3, e4, e5, ne6])]
                simp [List.range_succ, bv]
            · refine ⟨?_, rfl⟩
              rw [u64v_succ c (r0 := 0) (r1 := 0) (r2 := 0) (r3 := 0) (r4 := 0)
                (r5 := (u64b c 5).toNat + 1) (r6 := (u64b c 6).toNat) (r7 := (u64b c 7).toNat)
                (by simp [U64.wrappingSuccBytes, e0, e1, e2, e3, e4, ne5])]
              simp [List.range_succ, bv]
          · refine ⟨?_, rfl⟩
            rw [u64v_succ c (r0 := 0) (r1 := 0) (r2 := 0) (r3 := 0)
              (r4 := (u64b c 4).toNat + 1) (r5 := (u64b c 5).toNat)
              (r6 := (u64b c 6).toNat) (r7 := (u64b c 7).toNat)
              (by simp [U64.wrappingSuccBytes, e0, e1, e2, e3, ne4])]
            simp [List.range_succ, bv]
        · refine ⟨?_, rfl⟩
          rw [u64v_succ c (r0 := 0) (r1 := 0) (r2 := 0)
            (r3 := (u64b c 3).toNat + 1) (r4 := (u64b c 4).toNat)
            (r5 := (u64b c 5).toNat) (r6 := (u64b c 6).toNat) (r7 := (u64b c 7).toNat)
            (by simp [U64.wrappingSuccBytes, e0, e1, e2, ne3])]
          simp [List.range_succ, bv]
      · refine ⟨?_, rfl⟩
        rw [u64v_succ c (r0 := 0) (r1 := 0)
          (r2 := (u64b c 2).toNat + 1) (r3 := (u64b c 3).toNat) (r4 := (u64b c 4).toNat)
          (r5 := (u64b c 5).toNat) (r6 := (u64b c 6).toNat) (r7 := (u64b c 7).toNat)
          (by simp [U64.wrappingSuccBytes, e0, e1, ne2])]
        simp [List.range_succ, bv]
    · refine ⟨?_, rfl⟩
      rw [u64v_succ c (r0 := 0)
        (r1 := (u64b c 1).toNat + 1) (r2 := (u64b c 2).toNat) (r3 := (u64b c 3).toNat)
        (r4 := (u64b c 4).toNat) (r5 := (u64b c 5).toNat) (r6 := (u64b c 6).toNat)
        (r7 := (u64b c 7).toNat) (by simp [U64.wrappingSuccBytes, e0, ne1])]
      simp [List.range_succ, bv]
  · refine ⟨?_, rfl⟩
    rw [u64v_succ c (r0 := (u64b c 0).toNat + 1) (r1 := (u64b c 1).toNat)
      (r2 := (u64b c 2).toNat) (r3 := (u64b c 3).toNat) (r4 := (u64b c 4).toNat)
      (r5 := (u64b c 5).toNat) (r6 := (u64b c 6).toNat) (r7 := (u64b c 7).toNat)
      (by simp [U64.wrappingSuccBytes, ne0])]
    simp [List.range_succ, bv]

end Primitives

/-! ## Section 5: Operational `EvalFn` Contracts for BLAKE3 Compression -/

section Compression

variable {F : Type} [Field F] [DecidableEq F]
variable {world : World F} (hc : U32.Compatible F) (lib : Blake3CompressWorld world)

omit [DecidableEq F] in
private theorem stateL_length (s m : Blake3.Pure.Block) :
    (stateL (F := F) s m).length = 32 := by
  simp [stateL]

omit [DecidableEq F] in
private theorem proj_stateV_lo (s m : Blake3.Pure.Block) (i : Nat) (hi : i < 16) :
    projectValue (stateV (F := F) s m) i = .ok (wv s[i]) := by
  have hl : i < (stateL (F := F) s m).length := by rw [stateL_length]; omega
  have hl' : i < (List.ofFn (fun k : Fin 16 => (wv s[k] : SourceValue F))).length := by
    simpa using hi
  rw [stateV, proj_getElem _ _ hl]
  simp only [stateL]
  rw [List.getElem_append_left hl', List.getElem_ofFn]
  rfl

omit [DecidableEq F] in
private theorem proj_stateV_hi (s m : Blake3.Pure.Block) (j : Nat) (hj : j < 16) :
    projectValue (stateV (F := F) s m) (16 + j) = .ok (wv m[j]) := by
  have hl : 16 + j < (stateL (F := F) s m).length := by rw [stateL_length]; omega
  have hl' : (List.ofFn (fun k : Fin 16 => (wv s[k] : SourceValue F))).length ≤ 16 + j := by
    simp
  rw [stateV, proj_getElem _ _ hl]
  simp only [stateL]
  rw [List.getElem_append_right hl', List.getElem_ofFn]
  simp

private theorem mapM_some_eq {α β : Type} (f : α → Option β) (g : α → β)
    (hfg : ∀ a, f a = some (g a)) : ∀ l : List α, l.mapM f = some (l.map g)
  | [] => rfl
  | a :: l => by simp [List.mapM_cons, hfg, mapM_some_eq f g hfg l]

private theorem zipIdx_map_set {α : Type} (vs : List α) (i : Nat) (x : α) :
    (vs.zipIdx.map fun p => if p.2 == i then x else p.1) = vs.set i x := by
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_set]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := fun e => hij e.symm
    simp [hij, hji]

private theorem mapM_zipIdx_set {α : Type} (vs : List α) (i : Nat) (x : α) :
    (vs.zipIdx.mapM fun p => if (p.2 == i) = true then (some x : Option α) else some p.1) =
      some (vs.set i x) := by
  rw [mapM_some_eq _ (fun p => if (p.2 == i) = true then x else p.1)
    (fun p => by by_cases h : (p.2 == i) = true <;> simp [h]), zipIdx_map_set]

omit [Field F] [DecidableEq F] in
private theorem update_index (types : List (String × Aiur.Generic.Ty)) (vs : List (SourceValue F))
    (i n : Nat) (x : SourceValue F) (hn : vs.length = n) :
    Update.value types [[.index i n]] [.tuple vs, x] = .ok (.tuple (vs.set i x)) := by
  subst hn
  simp only [Update.value, Update.apply, Update.replace, Update.unpack, Update.pack,
    UpdateStep.owner, UpdateStep.width, UpdateStep.position, ↓reduceIte, bind, Option.bind, pure]
  erw [mapM_zipIdx_set]

omit [DecidableEq F] in
private theorem ofFn_set (v : Vector UInt32 16) (i : Nat) (hi : i < 16) (w : UInt32) :
    (List.ofFn fun k : Fin 16 => (wv (F := F) v[k])).set i (wv w) =
      List.ofFn fun k : Fin 16 => (wv (F := F) (v.set i w hi)[k]) := by
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp only [List.getElem_set, List.getElem_ofFn, Fin.getElem_fin, Vector.getElem_set]
  by_cases h : i = k <;> simp [h]

omit [DecidableEq F] in
private theorem update_stateV_lo (types : List (String × Aiur.Generic.Ty))
    (s m : Blake3.Pure.Block) (i : Fin 16) (w : UInt32) :
    Update.value types [[.index i.val 32]] [stateV (F := F) s m, wv w] =
      .ok (stateV (s.set i w) m) := by
  rw [stateV, update_index types (stateL s m) i.val 32 (wv w) (stateL_length s m), stateV]
  congr 2
  have hi : i.val < (List.ofFn (fun k : Fin 16 => (wv (F := F) s[k]))).length := by simp
  simp only [stateL]
  rw [List.set_append_left i.val (wv w) hi, ofFn_set s i.val i.isLt w]

omit [DecidableEq F] in
private theorem update_stateV_hi (types : List (String × Aiur.Generic.Ty))
    (s m : Blake3.Pure.Block) (j : Fin 16) (w : UInt32) :
    Update.value types [[.index (16 + j.val) 32]] [stateV (F := F) s m, wv w] =
      .ok (stateV s (m.set j w)) := by
  rw [stateV, update_index types (stateL s m) (16 + j.val) 32 (wv w) (stateL_length s m), stateV]
  congr 2
  apply List.ext_getElem (by simp [stateL])
  intro k h1 h2
  simp only [stateL, List.getElem_set]
  by_cases hlt : k < 16
  · have hne : 16 + j.val ≠ k := by omega
    have hl : k < (List.ofFn (fun i : Fin 16 => (wv (F := F) s[i]))).length := by simpa using hlt
    simp only [hne, ↓reduceIte, List.getElem_append_left hl]
  · have hge : (List.ofFn (fun i : Fin 16 => (wv (F := F) s[i]))).length ≤ k := by simp; omega
    rw [List.getElem_append_right hge, List.getElem_append_right hge]
    simp only [List.length_ofFn, List.getElem_ofFn, Fin.getElem_fin, Vector.getElem_set]
    by_cases heq : 16 + j.val = k
    · subst heq; simp
    · have hj' : j.val ≠ k - 16 := by omega
      simp [heq, hj']

/-! ### `Blake3::iv` -/

include lib in
theorem eval_iv {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "Blake3::iv" [] h r h') :
    r = vecV Blake3.Pure.iv ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.blake3_iv rfl ev
  have heach : ∀ q ∈ ivWordBytes, ∀ h1 rv h2,
      EvalExpr world [] []
        (.call "UInt32::from_bytes" (some [])
          [.array [gByte q.1, gByte q.2.1, gByte q.2.2.1, gByte q.2.2.2]]) h1 rv h2 →
      rv = w4 (UInt8.ofNat q.1) (UInt8.ofNat q.2.1)
              (UInt8.ofNat q.2.2.1) (UInt8.ofNat q.2.2.2) ∧ h2 = h1 := by
    intro ⟨a, b, c, d⟩ hmem h1 rv h2 e
    have hlt : a ∈ ivByteNums ∧ b ∈ ivByteNums ∧ c ∈ ivByteNums ∧ d ∈ ivByteNums ∧
        a < 256 ∧ b < 256 ∧ c < 256 ∧ d < 256 := by
      simp only [ivWordBytes, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> decide
    obtain ⟨va, _, eva, cal⟩ := evalExpr_call1_inv e
    obtain ⟨v0, v1, v2, v3, _, _, _, e0, e1, e2, e3, rfl⟩ := evalExpr_array4_inv eva
    obtain ⟨rfl, rfl⟩ := evalExpr_global_literal_inv (lib.const_bytes a hlt.1) e0
    obtain ⟨rfl, rfl⟩ := evalExpr_global_literal_inv (lib.const_bytes b hlt.2.1) e1
    obtain ⟨rfl, rfl⟩ := evalExpr_global_literal_inv (lib.const_bytes c hlt.2.2.1) e2
    obtain ⟨rfl, rfl⟩ := evalExpr_global_literal_inv (lib.const_bytes d hlt.2.2.2.1) e3
    obtain ⟨rfl, rfl⟩ := eval_u32_from_bytes lib cal
    exact ⟨by simp [w4, bv_ofNat hlt.2.2.2.2.1, bv_ofNat hlt.2.2.2.2.2.1,
      bv_ofNat hlt.2.2.2.2.2.2.1, bv_ofNat hlt.2.2.2.2.2.2.2], rfl⟩
  obtain ⟨rfl, rfl⟩ := evalExpr_array_map_inv ivWordBytes heach body
  refine ⟨?_, rfl⟩
  rw [← Aiur.Library.Blake3.iv_spec]
  simp only [vecV, List.ofFn_succ, List.ofFn_zero, ivWordBytes, List.map_cons, List.map_nil,
    Fin.getElem_fin]
  rfl

/-! ### `Blake3::g_function` and `Blake3::compress_inner_j` -/

include hc lib in
theorem eval_g_function {a b c d x y : UInt32} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "Blake3::g_function" [wv a, wv b, wv c, wv d, wv x, wv y] h r h') :
    r = vecV (Blake3.Pure.mix a b c d x y) ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.blake3_g_function rfl ev
  -- (a1, d1) = add3_xor_rotr16(a, b, x, d)
  obtain ⟨va1, vd1, _, ev1, k1⟩ := evalExpr_let_tuple2_inv body
  obtain ⟨u0, u1, u2, u3, _, _, _, _, e0, e1, e2, e3, cal1⟩ := evalExpr_call4_inv ev1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e3
  obtain ⟨hres1, rfl⟩ := eval_u32_add3_xor_rotr16 hc lib cal1
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hres1
  obtain ⟨rfl, rfl⟩ := hres1
  -- (c1, b1) = add_xor_rotr12(c, d1, b)
  obtain ⟨vc1, vb1, _, ev2, k2⟩ := evalExpr_let_tuple2_inv k1
  obtain ⟨u4, u5, u6, _, _, _, e4, e5, e6, cal2⟩ := evalExpr_call3_inv ev2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e4
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e5
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e6
  obtain ⟨hres2, rfl⟩ := eval_u32_add_xor_rotr12 hc lib cal2
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hres2
  obtain ⟨rfl, rfl⟩ := hres2
  -- (a2, d2) = add3_xor_rotr8(a1, b1, y, d1)
  obtain ⟨va2, vd2, _, ev3, k3⟩ := evalExpr_let_tuple2_inv k2
  obtain ⟨u7, u8, u9, u10, _, _, _, _, e7, e8, e9, e10, cal3⟩ := evalExpr_call4_inv ev3
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e7
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e8
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e9
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e10
  obtain ⟨hres3, rfl⟩ := eval_u32_add3_xor_rotr8 hc lib cal3
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hres3
  obtain ⟨rfl, rfl⟩ := hres3
  -- (c2, b2) = add_xor_rotr7(c1, d2, b1)
  obtain ⟨vc2, vb2, _, ev4, k4⟩ := evalExpr_let_tuple2_inv k3
  obtain ⟨u11, u12, u13, _, _, _, e11, e12, e13, cal4⟩ := evalExpr_call3_inv ev4
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e11
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e12
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e13
  obtain ⟨hres4, rfl⟩ := eval_u32_add_xor_rotr7 hc lib cal4
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hres4
  obtain ⟨rfl, rfl⟩ := hres4
  -- [a2, b2, c2, d2]
  obtain ⟨r0, r1, r2, r3, _, _, _, er0, er1, er2, er3, rfl⟩ := evalExpr_array4_inv k4
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) er0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) er1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) er2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) er3
  exact ⟨rfl, rfl⟩

private theorem evalExpr_updStep_inv {locals : Environment F Nat}
    {s m : Blake3.Pure.Block} {i : Fin 16} {n : String} {w : UInt32}
    {rest : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (hs : locals.find? (·.1 == "state") = some ("state", stateV s m))
    (hn : locals.find? (·.1 == n) = some (n, wv w))
    (ev : EvalExpr world [] locals
      (.letValue (.bind "state") (.update [[.index i.val 32]] [.var "state", .var n]) rest) h r h') :
    EvalExpr world [] (("state", stateV (s.set i w) m) :: locals) rest h r h' := by
  obtain ⟨v, _, evUp, kb⟩ := evalExpr_let_bind_inv ev
  obtain ⟨vb, vr, _, evb, evr, hup⟩ := evalExpr_update1_inv evUp
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hs evb
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hn evr
  rw [update_stateV_lo] at hup
  cases hup
  exact kb

private theorem evalExpr_gStep_inv (hc : U32.Compatible F) (lib : Blake3CompressWorld world)
    {locals : Environment F Nat} {s m : Blake3.Pure.Block} {a b c d : Fin 16}
    {jx jy : Nat} (hjx : jx < 16) (hjy : jy < 16)
    {rest : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (hloc : locals.find? (·.1 == "state") = some ("state", stateV s m))
    (ev : EvalExpr world [] locals (gStep a b c d jx jy rest) h r h') :
    ∃ locals' : Environment F Nat,
      locals'.find? (·.1 == "state") =
        some ("state", stateV (Blake3.Pure.g s a b c d m[jx] m[jy]) m) ∧
      EvalExpr world [] locals' rest h r h' := by
  unfold gStep at ev
  obtain ⟨va, vb, vc, vd, _, evG, kb⟩ := evalExpr_let_array4_inv ev
  obtain ⟨u0, u1, u2, u3, u4, u5, _, _, _, _, _, _, e0, e1, e2, e3, e4, e5, calG⟩ :=
    evalExpr_call6_inv evG
  have hlo : ∀ (idx : Fin 16) {rv : SourceValue F} {h1 h2 : Heap F},
      EvalExpr world [] locals (.index (.var "state") idx.val) h1 rv h2 →
      rv = wv s[idx.val] ∧ h2 = h1 := by
    intro idx rv h1 h2 e
    obtain ⟨vst, evst, pr⟩ := evalExpr_index_inv e
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hloc evst
    exact ⟨(Except.ok.inj ((proj_stateV_lo s m idx.val idx.isLt).symm.trans pr)).symm, rfl⟩
  have hhi : ∀ (idx : Nat) (hidx : idx < 16) {rv : SourceValue F} {h1 h2 : Heap F},
      EvalExpr world [] locals (.index (.var "state") (16 + idx)) h1 rv h2 →
      rv = wv m[idx] ∧ h2 = h1 := by
    intro idx hidx rv h1 h2 e
    obtain ⟨vst, evst, pr⟩ := evalExpr_index_inv e
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hloc evst
    exact ⟨(Except.ok.inj ((proj_stateV_hi s m idx hidx).symm.trans pr)).symm, rfl⟩
  obtain ⟨rfl, rfl⟩ := hlo a e0
  obtain ⟨rfl, rfl⟩ := hlo b e1
  obtain ⟨rfl, rfl⟩ := hlo c e2
  obtain ⟨rfl, rfl⟩ := hlo d e3
  obtain ⟨rfl, rfl⟩ := hhi jx hjx e4
  obtain ⟨rfl, rfl⟩ := hhi jy hjy e5
  obtain ⟨hmix, rfl⟩ := eval_g_function hc lib calG
  set mx := Blake3.Pure.mix s[a.val] s[b.val] s[c.val] s[d.val] m[jx] m[jy]
  have hv4 : (vecV mx : SourceValue F) = .tuple [wv mx[0], wv mx[1], wv mx[2], wv mx[3]] := rfl
  rw [hv4] at hmix
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hmix
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hmix
  have hst0 : ([("a", wv mx[0]), ("b", wv mx[1]), ("c", wv mx[2]), ("d", wv mx[3])] ++ locals).find?
      (·.1 == "state") = some ("state", stateV s m) := by simpa using hloc
  have kb1 := evalExpr_updStep_inv hst0 (by simp; rfl) kb
  have kb2 := evalExpr_updStep_inv (by simp; rfl) (by simp; rfl) kb1
  have kb3 := evalExpr_updStep_inv (by simp; rfl) (by simp; rfl) kb2
  have kb4 := evalExpr_updStep_inv (by simp; rfl) (by simp; rfl) kb3
  exact ⟨_, by simp [Blake3.Pure.g, mx], kb4⟩

include hc lib in
theorem eval_compress_inner_j {s m : Blake3.Pure.Block} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "Blake3::compress_inner_j" [stateV s m] h r h') :
    r = stateV (Aiur.Library.Blake3.compressInnerJ s m) m ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.blake3_compress_inner_j rfl ev
  obtain ⟨l1, h1, d1⟩ := evalExpr_gStep_inv hc lib (a := 0) (b := 4) (c := 8) (d := 12)
    (jx := 0) (jy := 1) (by decide) (by decide) (by simp; rfl) body
  obtain ⟨l2, h2, d2⟩ := evalExpr_gStep_inv hc lib (a := 1) (b := 5) (c := 9) (d := 13)
    (jx := 2) (jy := 3) (by decide) (by decide) h1 d1
  obtain ⟨l3, h3, d3⟩ := evalExpr_gStep_inv hc lib (a := 2) (b := 6) (c := 10) (d := 14)
    (jx := 4) (jy := 5) (by decide) (by decide) h2 d2
  obtain ⟨l4, h4, d4⟩ := evalExpr_gStep_inv hc lib (a := 3) (b := 7) (c := 11) (d := 15)
    (jx := 6) (jy := 7) (by decide) (by decide) h3 d3
  obtain ⟨l5, h5, d5⟩ := evalExpr_gStep_inv hc lib (a := 0) (b := 5) (c := 10) (d := 15)
    (jx := 8) (jy := 9) (by decide) (by decide) h4 d4
  obtain ⟨l6, h6, d6⟩ := evalExpr_gStep_inv hc lib (a := 1) (b := 6) (c := 11) (d := 12)
    (jx := 10) (jy := 11) (by decide) (by decide) h5 d5
  obtain ⟨l7, h7, d7⟩ := evalExpr_gStep_inv hc lib (a := 2) (b := 7) (c := 8) (d := 13)
    (jx := 12) (jy := 13) (by decide) (by decide) h6 d6
  obtain ⟨l8, h8, d8⟩ := evalExpr_gStep_inv hc lib (a := 3) (b := 4) (c := 9) (d := 14)
    (jx := 14) (jy := 15) (by decide) (by decide) h7 d7
  exact evalExpr_var_eq h8 d8

/-! ### `Blake3::compress` and `Blake3::compress_init` -/

/-- `n` rounds of `Blake3::compress` (each round applies `compressInnerJ` and `permute`). -/
def compressRounds : Nat → Blake3.Pure.Block → Blake3.Pure.Block →
    Blake3.Pure.Block × Blake3.Pure.Block
  | 0, s, m => (s, m)
  | n + 1, s, m =>
    compressRounds n (Aiur.Library.Blake3.compressInnerJ s m) (Aiur.Library.Blake3.permute m)

theorem compressRounds_seven (s m : Blake3.Pure.Block) :
    (compressRounds 7 s m).1 = Aiur.Library.Blake3.compressInnerI s m := rfl

include lib in
theorem eval_permute_state {s m : Blake3.Pure.Block} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "Blake3::permute_state" [stateV s m] h r h') :
    r = stateV s (Aiur.Library.Blake3.permute m) ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.blake3_permute_state rfl ev
  have hi32 : ∀ x ∈ permuteStateIndices, x < 32 := by decide
  obtain ⟨rfl, rfl⟩ := evalExpr_array_map_inv permuteStateIndices
    (g := fun i =>
      if hi : i < 16 then wv (F := F) s[i]
      else if hi2 : i - 16 < 16 then wv (F := F) m[i - 16]
      else .tuple [])
    (fun i hi _ _ _ ei => by
      obtain ⟨vst, evst, pr⟩ := evalExpr_index_inv ei
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evst
      by_cases hlt : i < 16
      · simp only [hlt, ↓reduceDIte]
        exact ⟨(Except.ok.inj ((proj_stateV_lo s m i hlt).symm.trans pr)).symm, trivial⟩
      · have hi2 : i - 16 < 16 := by have := hi32 i hi; omega
        have hproj : projectValue (stateV s m : SourceValue F) i = .ok (wv m[i - 16]) := by
          have h16 : 16 + (i - 16) = i := by omega
          simpa only [h16] using proj_stateV_hi s m (i - 16) hi2
        simp only [hlt, ↓reduceDIte, hi2]
        exact ⟨(Except.ok.inj (hproj.symm.trans pr)).symm, trivial⟩) body
  exact ⟨rfl, rfl⟩

private theorem output_ne_s7 (n : Nat) (hn : n < 8) : (s!"output{n}" == "s7") = false := by
  interval_cases n <;> decide

private theorem output_ne_output {m n : Nat} (hm : m < 8) (hn : n < 8) (hne : m ≠ n) :
    (s!"output{m}" == s!"output{n}") = false := by
  interval_cases m <;> interval_cases n <;> first | exact absurd rfl hne | decide

private theorem evalExpr_finalizeOutputs_inv (hc : U32.Compatible F)
    (lib : Blake3CompressWorld world) {s7 m : Blake3.Pure.Block} :
    ∀ (k : Nat) (hk : k ≤ 8) {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F},
      locals.find? (·.1 == "s7") = some ("s7", stateV s7 m) →
      (∀ i (hi : i < 8 - k), locals.find? (·.1 == s!"output{i}") =
        some (s!"output{i}", wv (s7[i]'(by omega) ^^^ s7[i + 8]'(by omega)))) →
      EvalExpr world [] locals (finalizeOutputsExpr k) h r h' →
      r = vecV (Aiur.Library.Blake3.finalizeState s7) ∧ h' = h
  | 0, _, _, _, _, _, _, hout, ev => by
    simp only [finalizeOutputsExpr] at ev
    obtain ⟨rfl, rfl⟩ := evalExpr_array_map_inv (List.range 8)
      (g := fun i => if hi : i < 8 then wv (s7[i]'(by omega) ^^^ s7[i + 8]'(by omega)) else .tuple [])
      (fun i hi _ _ _ ei => by
        have hilt : i < 8 := List.mem_range.mp hi
        simp only [hilt, ↓reduceDIte]
        exact evalExpr_var_eq (hout i (by omega)) ei) ev
    refine ⟨?_, rfl⟩
    simp only [vecV, Aiur.Library.Blake3.finalizeState]
    congr 1
  | k + 1, hk, locals, _, _, _, hs7, hout, ev => by
    simp only [finalizeOutputsExpr] at ev
    set idx := 8 - (k + 1)
    obtain ⟨vo, _, evo, kb⟩ := evalExpr_let_bind_inv ev
    obtain ⟨va, vb, _, _, eva, evb, calX⟩ := evalExpr_call2_inv evo
    obtain ⟨vsa, evsa, pra⟩ := evalExpr_index_inv eva
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hs7 evsa
    obtain rfl := Except.ok.inj ((proj_stateV_lo s7 m idx (by omega)).symm.trans pra)
    obtain ⟨vsb, evsb, prb⟩ := evalExpr_index_inv evb
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hs7 evsb
    obtain rfl := Except.ok.inj ((proj_stateV_lo s7 m (idx + 8) (by omega)).symm.trans prb)
    obtain ⟨rfl, rfl⟩ := eval_u32_xor hc lib calX
    have hs7' : ((s!"output{idx}", wv (s7[idx]'(by omega) ^^^ s7[idx + 8]'(by omega))) :: locals).find?
        (·.1 == "s7") = some ("s7", stateV s7 m) := by
      simp only [List.find?_cons, output_ne_s7 idx (by omega), hs7]
    have hout' : ∀ i (hi : i < 8 - k),
        ((s!"output{idx}", wv (s7[idx]'(by omega) ^^^ s7[idx + 8]'(by omega))) :: locals).find?
          (·.1 == s!"output{i}") =
          some (s!"output{i}", wv (s7[i]'(by omega) ^^^ s7[i + 8]'(by omega))) := by
      intro i hi
      by_cases hieq : i = idx
      · subst hieq; simp
      · simp only [List.find?_cons, output_ne_output (by omega) (by omega) (Ne.symm hieq),
          hout i (by omega)]
    exact evalExpr_finalizeOutputs_inv hc lib k (by omega) hs7' hout' kb

private theorem lo_word (c : UInt64) :
    Aiur.Library.Blake3.wordOfBytes (u64b c 0) (u64b c 1) (u64b c 2) (u64b c 3) = c.toUInt32 := by
  apply UInt32.ext
  rw [Aiur.Library.Blake3.wordOfBytes_toNat, UInt64.toNat_toUInt32]
  simp only [u64b_toNat, U32.pack]
  omega

private theorem hi_word (c : UInt64) :
    Aiur.Library.Blake3.wordOfBytes (u64b c 4) (u64b c 5) (u64b c 6) (u64b c 7) =
      (c >>> 32).toUInt32 := by
  apply UInt32.ext
  rw [Aiur.Library.Blake3.wordOfBytes_toNat, UInt64.toNat_toUInt32, UInt64.toNat_shiftRight]
  have hshift : (32 : UInt64).toNat % 64 = 32 := by decide
  rw [hshift, Nat.shiftRight_eq_div_pow]
  simp only [u64b_toNat, U32.pack]
  omega

omit [DecidableEq F] in
private theorem small_word {n : Nat} (hn : n < 256) :
    (.tuple [.field (n : F), .field 0, .field 0, .field 0] : SourceValue F) = wv n.toUInt32 := by
  have e : Aiur.Library.Blake3.wordOfBytes (UInt8.ofNat n) 0 0 0 = n.toUInt32 := by
    apply UInt32.ext
    rw [Aiur.Library.Blake3.wordOfBytes_toNat, toNat_ofNat_lt hn, Nat.toUInt32_eq, UInt32.toNat_ofNat']
    simp only [U32.pack, UInt8.toNat_zero]
    omega
  rw [← e, wv_wordOfBytes, w4]
  simp [bv_ofNat hn]

private theorem evalArgs_append_inv {types : Types} {locals : Environment F Nat}
    {xs ys : List (Aiur.Generic.Expr F)} {h h' : Heap F} {vs : List (SourceValue F)}
    (ev : EvalArgs world types locals (xs ++ ys) h vs h') :
    ∃ vxs vys hm, vs = vxs ++ vys ∧
      EvalArgs world types locals xs h vxs hm ∧
      EvalArgs world types locals ys hm vys h' := by
  induction xs generalizing h vs with
  | nil => exact ⟨[], vs, h, rfl, .nil, ev⟩
  | cons x tl ih =>
    cases ev with
    | cons hd tlEv =>
      obtain ⟨vxs, vys, hm, rfl, hxs, hys⟩ := ih tlEv
      exact ⟨_ :: vxs, vys, hm, rfl, .cons hd hxs, hys⟩

include hc lib in
/-- **`Blake3::compress`** runs all 7 BLAKE3 compression rounds and finalization in one
branchless row, computing `Blake3.Pure.compress` on its chaining value, 16-word message block,
64-bit counter, byte length (`< 256`), and flags (`< 256`). -/
theorem eval_compress {cv : Blake3.Pure.CV} {m : Blake3.Pure.Block} {c : UInt64}
    {len fl : Nat} (hlen : len < 256) (hfl : fl < 256) {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "Blake3::compress"
      [vecV cv, vecV m, u64v c, .field (len : F), .field (fl : F)] h r h') :
    r = vecV (Blake3.Pure.compress cv m c len.toUInt32 fl.toUInt32) ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.blake3_compress rfl ev
  obtain ⟨viv, _, eviv, k1⟩ := evalExpr_let_bind_inv body
  obtain ⟨rfl, rfl⟩ := eval_iv lib (evalExpr_call0_inv eviv)
  obtain ⟨viv0, _, eviv0, k2⟩ := evalExpr_let_bind_inv k1
  obtain ⟨vt0, evt0, pr0⟩ := evalExpr_index_inv eviv0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evt0
  obtain rfl := Except.ok.inj ((proj_vecV Blake3.Pure.iv 0 (by decide)).symm.trans pr0)
  obtain ⟨viv1, _, eviv1, k3⟩ := evalExpr_let_bind_inv k2
  obtain ⟨vt1, evt1, pr1⟩ := evalExpr_index_inv eviv1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evt1
  obtain rfl := Except.ok.inj ((proj_vecV Blake3.Pure.iv 1 (by decide)).symm.trans pr1)
  obtain ⟨viv2, _, eviv2, k4⟩ := evalExpr_let_bind_inv k3
  obtain ⟨vt2, evt2, pr2⟩ := evalExpr_index_inv eviv2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evt2
  obtain rfl := Except.ok.inj ((proj_vecV Blake3.Pure.iv 2 (by decide)).symm.trans pr2)
  obtain ⟨viv3, _, eviv3, k5⟩ := evalExpr_let_bind_inv k4
  obtain ⟨vt3, evt3, pr3⟩ := evalExpr_index_inv eviv3
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evt3
  obtain rfl := Except.ok.inj ((proj_vecV Blake3.Pure.iv 3 (by decide)).symm.trans pr3)
  obtain ⟨vcl, _, evcl, k6⟩ := evalExpr_let_bind_inv k5
  obtain ⟨vsl, _, evsl, calCL⟩ := evalExpr_call1_inv evcl
  obtain ⟨vc1, evc1, hsl1⟩ := evalExpr_slice_inv evsl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evc1
  obtain rfl := Except.ok.inj ((show sliceValue (u64v c : SourceValue F) 0 (some 4) =
    .ok (w4 (u64b c 0) (u64b c 1) (u64b c 2) (u64b c 3)) from rfl).symm.trans hsl1)
  obtain ⟨rfl, rfl⟩ := eval_u32_from_bytes lib calCL
  obtain ⟨vch, _, evch, k7⟩ := evalExpr_let_bind_inv k6
  obtain ⟨vsh, _, evsh, calCH⟩ := evalExpr_call1_inv evch
  obtain ⟨vc2, evc2, hsl2⟩ := evalExpr_slice_inv evsh
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evc2
  obtain rfl := Except.ok.inj ((show sliceValue (u64v c : SourceValue F) 4 (some 8) =
    .ok (w4 (u64b c 4) (u64b c 5) (u64b c 6) (u64b c 7)) from rfl).symm.trans hsl2)
  obtain ⟨rfl, rfl⟩ := eval_u32_from_bytes lib calCH
  obtain ⟨vlen, _, evlen, k8⟩ := evalExpr_let_bind_inv k7
  obtain ⟨vla, _, evla, calLen⟩ := evalExpr_call1_inv evlen
  obtain ⟨l0, l1, l2, l3, _, _, _, el0, el1, el2, el3, rfl⟩ := evalExpr_array4_inv evla
  obtain ⟨vlf, _, evlf, calLFF⟩ := evalExpr_call1_inv el0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evlf
  obtain ⟨rfl, rfl⟩ := eval_u8_from_field_lit lib calLFF
  obtain ⟨rfl, rfl⟩ := evalExpr_global_literal_inv (lib.const_bytes 0 (by decide)) el1
  obtain ⟨rfl, rfl⟩ := evalExpr_global_literal_inv (lib.const_bytes 0 (by decide)) el2
  obtain ⟨rfl, rfl⟩ := evalExpr_global_literal_inv (lib.const_bytes 0 (by decide)) el3
  obtain ⟨rfl, rfl⟩ := eval_u32_from_bytes lib calLen
  obtain ⟨vfl, _, evfl, k9⟩ := evalExpr_let_bind_inv k8
  obtain ⟨vfa, _, evfa, calFl⟩ := evalExpr_call1_inv evfl
  obtain ⟨f0, f1, f2, f3, _, _, _, ef0, ef1, ef2, ef3, rfl⟩ := evalExpr_array4_inv evfa
  obtain ⟨vff, _, evff, calFFF⟩ := evalExpr_call1_inv ef0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evff
  obtain ⟨rfl, rfl⟩ := eval_u8_from_field_lit lib calFFF
  obtain ⟨rfl, rfl⟩ := evalExpr_global_literal_inv (lib.const_bytes 0 (by decide)) ef1
  obtain ⟨rfl, rfl⟩ := evalExpr_global_literal_inv (lib.const_bytes 0 (by decide)) ef2
  obtain ⟨rfl, rfl⟩ := evalExpr_global_literal_inv (lib.const_bytes 0 (by decide)) ef3
  obtain ⟨rfl, rfl⟩ := eval_u32_from_bytes lib calFl
  obtain ⟨vst, _, evstAsc, k10⟩ := evalExpr_let_bind_inv k9
  have evst := evalExpr_ascribe_inv evstAsc
  cases evst with
  | array hargs =>
    obtain ⟨v12, v3, _, rfl, h12, h3⟩ := evalArgs_append_inv hargs
    obtain ⟨v1, v2, _, rfl, h1, h2⟩ := evalArgs_append_inv h12
    obtain ⟨rfl, rfl⟩ := evalArgs_map_inv (List.range 8)
      (g := fun i => if hi : i < 8 then wv cv[i] else .tuple [])
      (fun i hi _ _ _ ei => by
        have hilt : i < 8 := List.mem_range.mp hi
        simp only [hilt, ↓reduceDIte]
        obtain ⟨vt, evt, pr⟩ := evalExpr_index_inv ei
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evt
        exact ⟨(Except.ok.inj ((proj_vecV cv i hilt).symm.trans pr)).symm, rfl⟩) h1
    cases h2 with | cons e20 t20 =>
    cases t20 with | cons e21 t21 =>
    cases t21 with | cons e22 t22 =>
    cases t22 with | cons e23 t23 =>
    cases t23 with | cons e24 t24 =>
    cases t24 with | cons e25 t25 =>
    cases t25 with | cons e26 t26 =>
    cases t26 with | cons e27 t27 =>
    cases t27
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e20
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e21
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e22
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e23
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e24
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e25
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e26
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e27
    obtain ⟨rfl, rfl⟩ := evalArgs_map_inv (List.range 16)
      (g := fun i => if hi : i < 16 then wv m[i] else .tuple [])
      (fun i hi _ _ _ ei => by
        have hilt : i < 16 := List.mem_range.mp hi
        simp only [hilt, ↓reduceDIte]
        obtain ⟨vt, evt, pr⟩ := evalExpr_index_inv ei
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evt
        exact ⟨(Except.ok.inj ((proj_vecV m i hilt).symm.trans pr)).symm, rfl⟩) h3
    have hstEq : Value.tuple
        (((List.range 8).map fun i => if hi : i < 8 then wv (F := F) cv[i] else .tuple []) ++
         [wv Blake3.Pure.iv[0], wv Blake3.Pure.iv[1], wv Blake3.Pure.iv[2], wv Blake3.Pure.iv[3],
          w4 (u64b c 0) (u64b c 1) (u64b c 2) (u64b c 3),
          w4 (u64b c 4) (u64b c 5) (u64b c 6) (u64b c 7),
          .tuple [.field (len : F), .field 0, .field 0, .field 0],
          .tuple [.field (fl : F), .field 0, .field 0, .field 0]] ++
         ((List.range 16).map fun i => if hi : i < 16 then wv (F := F) m[i] else .tuple [])) =
        stateV (Blake3.Pure.initialWords cv c len.toUInt32 fl.toUInt32) m := by
      rw [small_word hlen, small_word hfl, ← wv_wordOfBytes (u64b c 0), lo_word,
        ← wv_wordOfBytes (u64b c 4), hi_word]
      simp only [stateV, stateL]
      congr 1
    rw [hstEq] at k10
    have hround : ∀ {locals : Environment F Nat} {vName nextName : String}
        {s m' : Blake3.Pure.Block} {rest : Aiur.Generic.Expr F} {h1 h2 : Heap F}
        {rv : SourceValue F},
        locals.find? (·.1 == vName) = some (vName, stateV s m') →
        EvalExpr world [] locals
          (.letValue (.bind nextName)
            (.call "Blake3::permute_state" (some [])
              [.call "Blake3::compress_inner_j" (some []) [.var vName]]) rest) h1 rv h2 →
        EvalExpr world []
          ((nextName, stateV (Aiur.Library.Blake3.compressInnerJ s m')
            (Aiur.Library.Blake3.permute m')) :: locals)
          rest h1 rv h2 := by
      intro locals vName nextName s m' rest h1 h2 rv hloc e
      obtain ⟨vs, _, evs, kb⟩ := evalExpr_let_bind_inv e
      obtain ⟨vcij, _, evcij, calPerm⟩ := evalExpr_call1_inv evs
      obtain ⟨vst, _, evst, calCij⟩ := evalExpr_call1_inv evcij
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hloc evst
      obtain ⟨rfl, rfl⟩ := eval_compress_inner_j hc lib calCij
      obtain ⟨rfl, rfl⟩ := eval_permute_state lib calPerm
      exact kb
    have k11 := hround (by simp only [List.find?_cons, beq_self_eq_true]; rfl) k10
    have k12 := hround (by simp only [List.find?_cons, beq_self_eq_true]; rfl) k11
    have k13 := hround (by simp only [List.find?_cons, beq_self_eq_true]; rfl) k12
    have k14 := hround (by simp only [List.find?_cons, beq_self_eq_true]; rfl) k13
    have k15 := hround (by simp only [List.find?_cons, beq_self_eq_true]; rfl) k14
    have k16 := hround (by simp only [List.find?_cons, beq_self_eq_true]; rfl) k15
    obtain ⟨vs7, _, evs7, k17⟩ := evalExpr_let_bind_inv k16
    obtain ⟨vs6, _, evs6, calCij7⟩ := evalExpr_call1_inv evs7
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp only [List.find?_cons, beq_self_eq_true]; rfl) evs6
    obtain ⟨rfl, rfl⟩ := eval_compress_inner_j hc lib calCij7
    obtain ⟨rfl, rfl⟩ := evalExpr_finalizeOutputs_inv hc lib 8 (by omega)
      (by simp only [List.find?_cons, beq_self_eq_true]; rfl) (fun _ hi => by omega) k17
    exact ⟨congrArg vecV (Aiur.Library.Blake3.compress_spec cv m c len.toUInt32 fl.toUInt32), rfl⟩

include hc lib in
/-- **`Blake3::compress_init`** computes `Blake3.Pure.compress` on its chaining value,
16-word message block, 64-bit counter, byte length (`< 256`), and flags (`< 256`). -/
theorem eval_compress_init {cv : Blake3.Pure.CV} {m : Blake3.Pure.Block} {c : UInt64}
    {len fl : Nat} (hlen : len < 256) (hfl : fl < 256) {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "Blake3::compress_init"
      [vecV cv, vecV m, u64v c, .field (len : F), .field (fl : F)] h r h') :
    r = vecV (Blake3.Pure.compress cv m c len.toUInt32 fl.toUInt32) ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.blake3_compress_init rfl ev
  obtain ⟨v0, v1, v2, v3, v4, _, _, _, _, _, e0, e1, e2, e3, e4, cal⟩ := evalExpr_call5_inv body
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e3
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) e4
  exact eval_compress hc lib hlen hfl cal

include hc lib in
/-- `Blake3::compress_init` with flags supplied as a `UInt32` (`fl.toNat < 256`). -/
theorem eval_compress_init' {cv : Blake3.Pure.CV} {m : Blake3.Pure.Block} {c : UInt64}
    {len : Nat} {fl : UInt32} (hlen : len < 256) (hfl : fl.toNat < 256) {r : SourceValue F}
    {h h' : Heap F}
    (ev : EvalFn world "Blake3::compress_init"
      [vecV cv, vecV m, u64v c, .field (len : F), .field (fl.toNat : F)] h r h') :
    r = vecV (Blake3.Pure.compress cv m c len.toUInt32 fl) ∧ h' = h := by
  obtain ⟨rfl, rfl⟩ := eval_compress_init hc lib hlen hfl ev
  exact ⟨by rw [show fl.toNat.toUInt32 = fl from UInt32.ofNat_toNat], rfl⟩

end Compression

section PackWord

variable {F : Type} [Field F] [DecidableEq F]
variable {world : World F} (lib : Blake3CompressWorld world)

include lib in
/-- **`Blake3::pack_word`**: compacts a 32-bit word into its scalar field value. -/
theorem eval_pack_word {w : UInt32} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "Blake3::pack_word" [wv w] h r h') :
    r = .field (w.toNat : F) ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.blake3_pack_word rfl ev
  obtain ⟨vc, _, evc, calCF⟩ := evalExpr_call1_inv body
  obtain ⟨vw, _, evw, calC⟩ := evalExpr_call1_inv evc
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evw
  obtain ⟨rfl, rfl⟩ := eval_u32_compact_wv lib calC
  exact eval_u32_compact_field lib calCF



private theorem bIdx_ne_digest (n : Nat) (hn : n < 8) : (s!"b{n}" == "digest") = false := by
  have hall : ((List.range 8).all fun i => !(s!"b{i}" == "digest")) = true := by decide
  have := List.all_eq_true.mp hall n (List.mem_range.mpr hn)
  simpa using this

private theorem bIdx_ne_raw (n : Nat) (hn : n < 32) : (s!"b{n}" == "raw") = false := by
  have hall : ((List.range 32).all fun i => !(s!"b{i}" == "raw")) = true := by decide
  have := List.all_eq_true.mp hall n (List.mem_range.mpr hn)
  simpa using this

private theorem bIdx_ne_bIdx {m n : Nat} (hm : m < 32) (hn : n < 32) (hne : m ≠ n) :
    (s!"b{m}" == s!"b{n}") = false := by
  have hall : ((List.range 32).all fun i =>
      (List.range 32).all fun j => (i == j) || !(s!"b{i}" == s!"b{j}")) = true := by decide
  have h1 := List.all_eq_true.mp hall m (List.mem_range.mpr hm)
  have h2 := List.all_eq_true.mp h1 n (List.mem_range.mpr hn)
  simp only [beq_false_of_ne hne, Bool.false_or, Bool.not_eq_true'] at h2
  exact h2

omit [DecidableEq F] in
private theorem proj_wv (w : UInt32) (j : Nat) (hj : j < 4) :
    projectValue (wv (F := F) w) j = .ok (bv (Blake3.Pure.wordBytes w)[j]) := by
  interval_cases j <;> rfl

private theorem evalExpr_digestBytesGo_inv (lib : Blake3CompressWorld world) {cv : Blake3.Pure.CV} :
    ∀ (k : Nat) (hk : k ≤ 8) {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F},
      locals.find? (·.1 == "digest") = some ("digest", vecV cv) →
      (∀ i (hi : i < 8 - k), locals.find? (·.1 == s!"b{i}") = some (s!"b{i}", wv cv[i])) →
      EvalExpr world [] locals (digestBytesGo k) h r h' →
      r = digestV (Blake3.Pure.cvBytes cv) ∧ h' = h
  | 0, _, locals, h, h', r, _, hb, ev => by
    simp only [digestBytesGo] at ev
    obtain ⟨rfl, rfl⟩ := evalExpr_array_map_inv (List.range 32)
      (g := fun i => if hi : i < 32 then bv (Blake3.Pure.wordBytes cv[i / 4])[i % 4] else .tuple [])
      (fun i hi h1 rv h2 ei => by
        have hilt : i < 32 := List.mem_range.mp hi
        simp only [hilt, ↓reduceDIte]
        obtain ⟨vb, evb, pr⟩ := evalExpr_index_inv ei
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (hb (i / 4) (by omega)) evb
        exact ⟨(Except.ok.inj ((proj_wv cv[i / 4] (i % 4) (Nat.mod_lt i (by omega))).symm.trans pr)).symm, rfl⟩) ev
    refine ⟨?_, rfl⟩
    unfold digestV
    exact congrArg Value.tuple (List.ext_getElem (by simp) fun i h1 _ => by
      simp only [List.length_map, List.length_range] at h1
      simp [h1, Blake3.Pure.cvBytes])
  | k + 1, hk, locals, h, h', r, hdig, hb, ev => by
    simp only [digestBytesGo] at ev
    set idx := 8 - (k + 1)
    obtain ⟨vb, _, evb, kb⟩ := evalExpr_let_bind_inv ev
    obtain ⟨vw, _, evw, calTB⟩ := evalExpr_call1_inv evb
    obtain ⟨vd, evd, pr⟩ := evalExpr_index_inv evw
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hdig evd
    obtain rfl := Except.ok.inj ((proj_vecV cv idx (by omega)).symm.trans pr)
    obtain ⟨rfl, rfl⟩ := eval_u32_to_bytes lib calTB
    have hdig' : ((s!"b{idx}", wv (cv[idx]'(by omega))) :: locals).find? (·.1 == "digest") =
        some ("digest", vecV cv) := by
      simp only [List.find?_cons, bIdx_ne_digest idx (by omega), hdig]
    have hb' : ∀ i (hi : i < 8 - k),
        ((s!"b{idx}", wv (cv[idx]'(by omega))) :: locals).find? (·.1 == s!"b{i}") =
          some (s!"b{i}", wv cv[i]) := by
      intro i hi
      by_cases heq : i = idx
      · subst heq; simp
      · simp only [List.find?_cons, bIdx_ne_bIdx (by omega) (by omega) (Ne.symm heq),
          hb i (by omega)]
    exact evalExpr_digestBytesGo_inv lib k (by omega) hdig' hb' kb

include lib in
/-- **`Blake3::digest_bytes`**: unpacks an 8-word chaining value into its 32 little-endian bytes
(`Blake3.Pure.cvBytes`). -/
theorem eval_digest_bytes {cv : Blake3.Pure.CV} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "Blake3::digest_bytes" [vecV cv] h r h') :
    r = digestV (Blake3.Pure.cvBytes cv) ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.blake3_digest_bytes rfl ev
  exact evalExpr_digestBytesGo_inv lib 8 (by omega) (by simp) (fun _ hi => by omega) body

private theorem evalArgs_map_exists {α : Type*} {locals : Environment F Nat}
    {f : α → Aiur.Generic.Expr F} {P : α → SourceValue F → Prop}
    (xs : List α)
    (heach : ∀ x ∈ xs, ∀ h r h', EvalExpr world [] locals (f x) h r h' → P x r ∧ h' = h)
    {h h' : Heap F} {vs : List (SourceValue F)}
    (ev : EvalArgs world [] locals (xs.map f) h vs h') :
    List.Forall₂ P xs vs ∧ h' = h := by
  induction xs generalizing h vs with
  | nil => cases ev; exact ⟨.nil, rfl⟩
  | cons x tl ih =>
    cases ev with
    | cons hd tlEv =>
      obtain ⟨hx, rfl⟩ := heach x List.mem_cons_self _ _ _ hd
      obtain ⟨htl, rfl⟩ := ih (fun y hy => heach y (List.mem_cons_of_mem _ hy)) tlEv
      exact ⟨.cons hx htl, rfl⟩

include lib in
/-- **`Blake3::address_to_fields`**: reads the 32 entries of its input as field elements
(`UInt8::to_field` is the identity on a byte value). -/
theorem eval_address_to_fields {x r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "Blake3::address_to_fields" [x] h r h') :
    h' = h ∧ ∃ (l : List (SourceValue F)) (hl : l.length = 32), r = .tuple l ∧
      ∀ i (hi : i < 32), projectValue x i = .ok (l[i]'(hl ▸ hi)) := by
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.blake3_address_to_fields rfl ev
  cases body with
  | array hargs =>
    obtain ⟨hrel, rfl⟩ := evalArgs_map_exists (List.range 32)
      (P := fun i v => projectValue x i = .ok v)
      (fun i _ h1 rv h2 ei => by
        obtain ⟨vi, _, evi, cal⟩ := evalExpr_call1_inv ei
        obtain ⟨vt, evt, pr⟩ := evalExpr_index_inv evi
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evt
        obtain ⟨rfl, rfl⟩ := eval_u8_to_field lib cal
        exact ⟨pr, rfl⟩) hargs
    have hlen : _ = 32 := (List.forall₂_iff_get.mp hrel).1.symm.trans (List.length_range (n := 32))
    refine ⟨rfl, _, hlen, rfl, ?_⟩
    intro i hi
    have hget := (List.forall₂_iff_get.mp hrel).2 i (by simp [hi]) (by omega)
    simpa [List.getElem_range] using hget

include lib in
/-- **`Blake3::address_to_fields` on a represented 32-byte digest**: equals
`Aiur.Library.Blake3.addressToFields F addr`. -/
theorem eval_address_to_fields_digestV {addr : Blake3.Pure.Digest} {r : SourceValue F}
    {h h' : Heap F} (ev : EvalFn world "Blake3::address_to_fields" [digestV addr] h r h') :
    r = .tuple ((Aiur.Library.Blake3.addressToFields F addr).toList.map .field) ∧ h' = h := by
  obtain ⟨rfl, l, hlen, rfl, hproj⟩ := eval_address_to_fields lib ev
  refine ⟨?_, rfl⟩
  exact congrArg Value.tuple (List.ext_getElem (by simp [hlen]) fun i h1 _ => by
    have hi : i < 32 := by omega
    have hli : l[i] = bv addr[i] :=
      (Except.ok.inj ((proj_digestV addr i hi).symm.trans (hproj i hi))).symm
    rw [hli]
    simp [bv, Aiur.Library.Blake3.addressToFields])

private theorem evalExpr_addrFromFieldsGo_inv (lib : Blake3CompressWorld world)
    {raw : SourceValue F} :
    ∀ (k : Nat) (hk : k ≤ 16) (acc : List UInt8),
      acc.length = 2 * (16 - k) →
      (∀ i (hi : i < acc.length), projectValue raw i = .ok (bv acc[i])) →
      ∀ {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F},
        locals.find? (·.1 == "raw") = some ("raw", raw) →
        (∀ i (hi : i < acc.length), locals.find? (·.1 == s!"b{i}") = some (s!"b{i}", bv acc[i])) →
        EvalExpr world [] locals (addrFromFieldsGo k) h r h' →
        ∃ d : Blake3.Pure.Digest, r = digestV d ∧
          (∀ i (hi : i < 32), projectValue raw i = .ok (bv d[i])) ∧ h' = h
  | 0, _, acc, hlen, hpr, locals, h, h', r, _, hb, ev => by
    simp only [addrFromFieldsGo] at ev
    have h32 : acc.length = 32 := by omega
    let d : Blake3.Pure.Digest := Vector.ofFn fun i : Fin 32 => acc[i.val]'(by omega)
    obtain ⟨rfl, rfl⟩ := evalExpr_array_map_inv (List.range 32)
      (g := fun i => if hi : i < 32 then bv d[i] else .tuple [])
      (fun i hi _ _ _ ei => by
        have hilt : i < 32 := List.mem_range.mp hi
        simp only [hilt, ↓reduceDIte, d, Vector.getElem_ofFn]
        exact evalExpr_var_eq (hb i (by omega)) ei) ev
    refine ⟨d, ?_, ?_, rfl⟩
    · unfold digestV
      exact congrArg Value.tuple (List.ext_getElem (by simp) fun i h1 _ => by
        simp only [List.length_map, List.length_range] at h1
        simp [h1])
    · intro i hi
      simp only [d, Vector.getElem_ofFn]
      exact hpr i (by omega)
  | k + 1, hk, acc, hlen, hpr, locals, h, h', r, hraw, hb, ev => by
    simp only [addrFromFieldsGo] at ev
    set idx := 16 - (k + 1)
    set i0 := 2 * idx
    set i1 := 2 * idx + 1
    obtain ⟨vb0, vb1, _, evPair, kb⟩ := evalExpr_let_tuple2_inv ev
    obtain ⟨v0, v1, _, _, ev0, ev1, calFF⟩ := evalExpr_call2_inv evPair
    obtain ⟨vr0, evr0, pr0⟩ := evalExpr_index_inv ev0
    obtain ⟨he0, rfl⟩ := evalExpr_var_eq hraw evr0
    rw [he0] at pr0
    obtain ⟨vr1, evr1, pr1⟩ := evalExpr_index_inv ev1
    obtain ⟨he1, rfl⟩ := evalExpr_var_eq hraw evr1
    rw [he1] at pr1
    obtain ⟨c0, c1, rfl, rfl, hpair, rfl⟩ := eval_u8_from_fields lib calFF
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hpair
    obtain ⟨rfl, rfl⟩ := hpair
    have hlen' : (acc ++ [c0, c1]).length = 2 * (16 - k) := by simp [hlen]; omega
    have hpr' : ∀ i (hi : i < (acc ++ [c0, c1]).length),
        projectValue raw i = .ok (bv (acc ++ [c0, c1])[i]) := by
      intro i hi
      by_cases hlt : i < acc.length
      · rw [List.getElem_append_left hlt]; exact hpr i hlt
      · rw [List.getElem_append_right (by omega)]
        by_cases h0 : i = i0
        · subst h0
          have he0 : i0 - acc.length = 0 := by omega
          simpa [he0] using pr0
        · have h1 : i = i1 := by simp [hlen] at hi; omega
          subst h1
          have he1 : i1 - acc.length = 1 := by omega
          simpa [he1] using pr1
    have hraw' : ((s!"b{i0}", bv (F := F) c0) :: (s!"b{i1}", bv c1) :: locals).find? (·.1 == "raw") =
        some ("raw", raw) := by
      simp only [List.find?_cons, bIdx_ne_raw i0 (by omega), bIdx_ne_raw i1 (by omega), hraw]
    have hb' : ∀ i (hi : i < (acc ++ [c0, c1]).length),
        ((s!"b{i0}", bv (F := F) c0) :: (s!"b{i1}", bv c1) :: locals).find? (·.1 == s!"b{i}") =
          some (s!"b{i}", bv (acc ++ [c0, c1])[i]) := by
      intro i hi
      by_cases h0 : i = i0
      · subst h0
        have he0 : (acc ++ [c0, c1])[i0]'(by omega) = c0 := by
          rw [List.getElem_append_right (by omega)]; simp [show i0 - acc.length = 0 by omega]
        simp [he0]
      · by_cases h1 : i = i1
        · subst h1
          have he1 : (acc ++ [c0, c1])[i1]'(by omega) = c1 := by
            rw [List.getElem_append_right (by omega)]; simp [show i1 - acc.length = 1 by omega]
          simp only [List.find?_cons, bIdx_ne_bIdx (by omega) (by omega) (Ne.symm h0),
            beq_self_eq_true, he1]
        · have hlt : i < acc.length := by simp [hlen] at hi; omega
          rw [List.getElem_append_left hlt]
          simp only [List.find?_cons,
            bIdx_ne_bIdx (by omega) (by omega) (Ne.symm h0),
            bIdx_ne_bIdx (by omega) (by omega) (Ne.symm h1),
            hb i hlt]
    exact evalExpr_addrFromFieldsGo_inv lib k (by omega) (acc ++ [c0, c1]) hlen' hpr' hraw' hb' kb

include lib in
/-- **`Blake3::address_from_fields`**: range-checks 32 raw field elements into bytes and returns
the represented 32-byte digest `digestV d`. -/
theorem eval_address_from_fields {raw r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "Blake3::address_from_fields" [raw] h r h') :
    ∃ d : Blake3.Pure.Digest, r = digestV d ∧
      (∀ i (hi : i < 32), projectValue raw i = .ok (bv d[i])) ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.blake3_address_from_fields rfl ev
  exact evalExpr_addrFromFieldsGo_inv lib 16 (by omega) [] (by simp) (fun _ hi => by simp at hi)
    (by simp) (fun _ hi => by simp at hi) body


end PackWord

end IxCC.AiurBackend.Blake3Spec.CW
