import IxCCAiur.Lower
import Aiur.Generic.SourceSemantics
import Aiur.Generic.Equality

set_option autoImplicit false

namespace IxCC.AiurBackend.Gadgets

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library

variable {F : Type} [Field F] [DecidableEq F]

private abbrev u8f (e : Aiur.Generic.Expr F) : Aiur.Generic.Expr F :=
  .call "UInt8::to_field" (some []) [e]

private def u8ToFieldBody : Aiur.Generic.Expr F := .var "byte"

private def u8FromFieldsBody : Aiur.Generic.Expr F :=
  .letValue .wildcard (.call "UInt8::range_pair" (some []) [.var "a", .var "b"])
    (.tuple [.var "a", .var "b"])

private def u8SplitSumBody : Aiur.Generic.Expr F :=
  .letValue (.bind "byte") (.call "UInt8::raw_sum_byte" (some []) [.var "sum"])
    (.tuple [.var "byte",
      .binary .div (.binary .sub (.var "sum") (.var "byte")) (.literal (256 : F))])

private def u8RawAndBody : Aiur.Generic.Expr F :=
  .letValue (.bind "x") (.call "UInt8::raw_xor" (some []) [.var "a", .var "b"])
    (.binary .div (.binary .sub (.binary .add (.var "a") (.var "b")) (.var "x")) (.literal (2 : F)))

private def u8RawOrBody : Aiur.Generic.Expr F :=
  .letValue (.bind "x") (.call "UInt8::raw_xor" (some []) [.var "a", .var "b"])
    (.binary .div (.binary .add (.binary .add (.var "a") (.var "b")) (.var "x")) (.literal (2 : F)))

private def u8AndBody : Aiur.Generic.Expr F :=
  .call "UInt8::raw_and" (some []) [.var "a", .var "b"]

private def u8OrBody : Aiur.Generic.Expr F :=
  .call "UInt8::raw_or" (some []) [.var "a", .var "b"]

private def u8XorBody : Aiur.Generic.Expr F :=
  .call "UInt8::raw_xor" (some []) [.var "a", .var "b"]

private def u64ToFieldBody : Aiur.Generic.Expr F :=
  .letValue (.array [.bind "b0", .bind "b1", .bind "b2", .bind "b3",
                     .bind "b4", .bind "b5", .bind "b6", .bind "b7"]) (.var "x") <|
  .letValue .wildcard
    (.builtin (.assertEq { message := some "u64 -> field: value exceeds 2^56 (top byte must be zero)",
                           runtimeCheck := true })
      [u8f (.var "b7"), .literal (0 : F)]) <|
  .binary .add
    (.binary .add
      (.binary .add
        (.binary .add
          (.binary .add
            (.binary .add (u8f (.var "b0"))
              (.binary .mul (.literal (256 : F)) (u8f (.var "b1"))))
            (.binary .mul (.literal (65536 : F)) (u8f (.var "b2"))))
          (.binary .mul (.literal (16777216 : F)) (u8f (.var "b3"))))
        (.binary .mul (.literal (4294967296 : F)) (u8f (.var "b4"))))
      (.binary .mul (.literal (1099511627776 : F)) (u8f (.var "b5"))))
    (.binary .mul (.literal (281474976710656 : F)) (u8f (.var "b6")))

private def u64FromFieldBody : Aiur.Generic.Expr F :=
  .letValue (.array [.bind "h0", .bind "h1", .bind "h2", .bind "h3",
                     .bind "h4", .bind "h5", .bind "h6", .bind "h7"])
    (.hint (.array .field 8) (.var "value") "bytes_le") <|
  .letValue (.tuple [.bind "b0", .bind "b1"])
    (.call "UInt8::from_fields" (some []) [.var "h0", .var "h1"]) <|
  .letValue (.tuple [.bind "b2", .bind "b3"])
    (.call "UInt8::from_fields" (some []) [.var "h2", .var "h3"]) <|
  .letValue (.tuple [.bind "b4", .bind "b5"])
    (.call "UInt8::from_fields" (some []) [.var "h4", .var "h5"]) <|
  .letValue (.tuple [.bind "b6", .bind "b7"])
    (.call "UInt8::from_fields" (some []) [.var "h6", .var "h7"]) <|
  .letValue (.bind "bytes")
    (.array [.var "b0", .var "b1", .var "b2", .var "b3",
             .var "b4", .var "b5", .var "b6", .var "b7"]) <|
  .letValue .wildcard
    (.builtin (.assertEq { message := some "u64 bytes do not recompose to the field value",
                           runtimeCheck := false })
      [.call "UInt64::to_field" (some []) [.var "bytes"], .var "value"]) <|
  .var "bytes"

private def u64IsZeroBody : Aiur.Generic.Expr F :=
  .matchValue (.var "x")
    [(.array (List.replicate 8 (.global "UInt8::BYTE_0" (some .field))), .literal (1 : F)),
     (.wildcard, .literal (0 : F))]

private def subStepExpr (i : Nat) (cin : String) : Aiur.Generic.Expr F :=
  .call "UInt8::split_sum" (some [])
    [.binary .add
      (.binary .sub
        (.binary .add (u8f (.index (.var "a") i)) (.literal (255 : F)))
        (u8f (.index (.var "b") i)))
      (u8f (.var cin))]

private def u64SubWithBorrowBody : Aiur.Generic.Expr F :=
  .letValue (.tuple [.bind "s0", .bind "c1"])
    (.call "UInt8::split_sum" (some [])
      [.binary .sub
        (.binary .add (u8f (.index (.var "a") 0)) (.literal (256 : F)))
        (u8f (.index (.var "b") 0))]) <|
  .letValue (.tuple [.bind "s1", .bind "c2"]) (subStepExpr 1 "c1") <|
  .letValue (.tuple [.bind "s2", .bind "c3"]) (subStepExpr 2 "c2") <|
  .letValue (.tuple [.bind "s3", .bind "c4"]) (subStepExpr 3 "c3") <|
  .letValue (.tuple [.bind "s4", .bind "c5"]) (subStepExpr 4 "c4") <|
  .letValue (.tuple [.bind "s5", .bind "c6"]) (subStepExpr 5 "c5") <|
  .letValue (.tuple [.bind "s6", .bind "c7"]) (subStepExpr 6 "c6") <|
  .letValue (.tuple [.bind "s7", .bind "c8"]) (subStepExpr 7 "c7") <|
  .tuple
    [.array [.var "s0", .var "s1", .var "s2", .var "s3",
             .var "s4", .var "s5", .var "s6", .var "s7"],
     .binary .sub (.literal (1 : F)) (u8f (.var "c8"))]

private def u64MulColumnBody : Aiur.Generic.Expr F :=
  .letValue (.bind "bytes") (.hint (.array .field 8) (.var "x") "bytes_le") <|
  .letValue (.tuple [.bind "r0", .bind "r1"])
    (.call "UInt8::from_fields" (some []) [.index (.var "bytes") 0, .index (.var "bytes") 1]) <|
  .letValue (.tuple [.bind "c0", .bind "c1"])
    (.call "UInt8::from_fields" (some []) [.index (.var "bytes") 2, .index (.var "bytes") 3]) <|
  .letValue (.tuple [.bind "c2", .wildcard])
    (.call "UInt8::from_fields" (some []) [.index (.var "bytes") 4, .literal (0 : F)]) <|
  .letValue .wildcard
    (.builtin (.assertEq { message := some "mul: column hint does not recompose",
                           runtimeCheck := false })
      [.var "x",
       .binary .add
         (.binary .add (u8f (.var "r0")) (.binary .mul (.literal (256 : F)) (u8f (.var "r1"))))
         (.binary .mul (.literal (65536 : F))
           (.binary .add
             (.binary .add (u8f (.var "c0")) (.binary .mul (.literal (256 : F)) (u8f (.var "c1"))))
             (.binary .mul (.literal (65536 : F)) (u8f (.var "c2")))))]) <|
  .tuple [.array [.var "r0", .var "r1"], .array [.var "c0", .var "c1", .var "c2"]]

private def limbExpr (v : String) (i j : Nat) : Aiur.Generic.Expr F :=
  .binary .add (u8f (.index (.var v) i))
    (.binary .mul (.literal (256 : F)) (u8f (.index (.var v) j)))

private def addCarryExpr (base : Aiur.Generic.Expr F) (c : String) : Aiur.Generic.Expr F :=
  .binary .add
    (.binary .add
      (.binary .add base (u8f (.index (.var c) 0)))
      (.binary .mul (.literal (256 : F)) (u8f (.index (.var c) 1))))
    (.binary .mul (.literal (65536 : F)) (u8f (.index (.var c) 2)))

private def u64MulBody : Aiur.Generic.Expr F :=
  .letValue (.bind "a0") (limbExpr "a" 0 1) <|
  .letValue (.bind "b0") (limbExpr "b" 0 1) <|
  .letValue (.bind "a1") (limbExpr "a" 2 3) <|
  .letValue (.bind "b1") (limbExpr "b" 2 3) <|
  .letValue (.bind "a2") (limbExpr "a" 4 5) <|
  .letValue (.bind "b2") (limbExpr "b" 4 5) <|
  .letValue (.bind "a3") (limbExpr "a" 6 7) <|
  .letValue (.bind "b3") (limbExpr "b" 6 7) <|
  .letValue (.tuple [.bind "r0", .bind "c0"])
    (.call "UInt64::mul_column" (some []) [.binary .mul (.var "a0") (.var "b0")]) <|
  .letValue (.tuple [.bind "r1", .bind "c1"])
    (.call "UInt64::mul_column" (some [])
      [addCarryExpr (.binary .add (.binary .mul (.var "a0") (.var "b1"))
                                  (.binary .mul (.var "a1") (.var "b0"))) "c0"]) <|
  .letValue (.tuple [.bind "r2", .bind "c2"])
    (.call "UInt64::mul_column" (some [])
      [addCarryExpr (.binary .add (.binary .add (.binary .mul (.var "a0") (.var "b2"))
                                                (.binary .mul (.var "a1") (.var "b1")))
                                  (.binary .mul (.var "a2") (.var "b0"))) "c1"]) <|
  .letValue (.tuple [.bind "r3", .bind "c3"])
    (.call "UInt64::mul_column" (some [])
      [addCarryExpr (.binary .add (.binary .add (.binary .add (.binary .mul (.var "a0") (.var "b3"))
                                                              (.binary .mul (.var "a1") (.var "b2")))
                                                (.binary .mul (.var "a2") (.var "b1")))
                                  (.binary .mul (.var "a3") (.var "b0"))) "c2"]) <|
  .letValue (.tuple [.bind "r4", .bind "c4"])
    (.call "UInt64::mul_column" (some [])
      [addCarryExpr (.binary .add (.binary .add (.binary .mul (.var "a1") (.var "b3"))
                                                (.binary .mul (.var "a2") (.var "b2")))
                                  (.binary .mul (.var "a3") (.var "b1"))) "c3"]) <|
  .letValue (.tuple [.bind "r5", .bind "c5"])
    (.call "UInt64::mul_column" (some [])
      [addCarryExpr (.binary .add (.binary .mul (.var "a2") (.var "b3"))
                                  (.binary .mul (.var "a3") (.var "b2"))) "c4"]) <|
  .letValue (.tuple [.bind "r6", .bind "c6"])
    (.call "UInt64::mul_column" (some [])
      [addCarryExpr (.binary .mul (.var "a3") (.var "b3")) "c5"]) <|
  .letValue .wildcard
    (.builtin (.assertEq { message := some "mul: final carry exceeds one radix digit",
                           runtimeCheck := true })
      [u8f (.index (.var "c6") 2), .literal (0 : F)]) <|
  .tuple
    [.array [.index (.var "r0") 0, .index (.var "r0") 1,
             .index (.var "r1") 0, .index (.var "r1") 1,
             .index (.var "r2") 0, .index (.var "r2") 1,
             .index (.var "r3") 0, .index (.var "r3") 1],
     .array [.index (.var "r4") 0, .index (.var "r4") 1,
             .index (.var "r5") 0, .index (.var "r5") 1,
             .index (.var "r6") 0, .index (.var "r6") 1,
             .index (.var "c6") 0, .index (.var "c6") 1]]

private def u64BitwiseBody (op : String) : Aiur.Generic.Expr F :=
  .letValue (.array [.bind "a0", .bind "a1", .bind "a2", .bind "a3",
                     .bind "a4", .bind "a5", .bind "a6", .bind "a7"]) (.var "a") <|
  .letValue (.array [.bind "b0", .bind "b1", .bind "b2", .bind "b3",
                     .bind "b4", .bind "b5", .bind "b6", .bind "b7"]) (.var "b") <|
  .array
    [.call op (some []) [.var "a0", .var "b0"],
     .call op (some []) [.var "a1", .var "b1"],
     .call op (some []) [.var "a2", .var "b2"],
     .call op (some []) [.var "a3", .var "b3"],
     .call op (some []) [.var "a4", .var "b4"],
     .call op (some []) [.var "a5", .var "b5"],
     .call op (some []) [.var "a6", .var "b6"],
     .call op (some []) [.var "a7", .var "b7"]]

private def u64AddStepExpr (i : Nat) (cin : String) : Aiur.Generic.Expr F :=
  .call "UInt8::split_sum" (some [])
    [.binary .add
      (.binary .add (u8f (.index (.var "a") i)) (u8f (.index (.var "b") i)))
      (u8f (.var cin))]

/-- Expected elaborated body of `UInt64::from_fields(raw)`. -/
def u64FromFieldsBody : Aiur.Generic.Expr F :=
  .letValue (.tuple [.bind "b0", .bind "b1"])
    (.call "UInt8::from_fields" (some []) [.index (.var "raw") 0, .index (.var "raw") 1]) <|
  .letValue (.tuple [.bind "b2", .bind "b3"])
    (.call "UInt8::from_fields" (some []) [.index (.var "raw") 2, .index (.var "raw") 3]) <|
  .letValue (.tuple [.bind "b4", .bind "b5"])
    (.call "UInt8::from_fields" (some []) [.index (.var "raw") 4, .index (.var "raw") 5]) <|
  .letValue (.tuple [.bind "b6", .bind "b7"])
    (.call "UInt8::from_fields" (some []) [.index (.var "raw") 6, .index (.var "raw") 7]) <|
  .array [.var "b0", .var "b1", .var "b2", .var "b3",
          .var "b4", .var "b5", .var "b6", .var "b7"]

/-- Expected elaborated body of `UInt64::add(a, b)`. -/
def u64AddBody : Aiur.Generic.Expr F :=
  .letValue (.tuple [.bind "s0", .bind "c1"])
    (.call "UInt8::split_sum" (some [])
      [.binary .add (u8f (.index (.var "a") 0)) (u8f (.index (.var "b") 0))]) <|
  .letValue (.tuple [.bind "s1", .bind "c2"]) (u64AddStepExpr 1 "c1") <|
  .letValue (.tuple [.bind "s2", .bind "c3"]) (u64AddStepExpr 2 "c2") <|
  .letValue (.tuple [.bind "s3", .bind "c4"]) (u64AddStepExpr 3 "c3") <|
  .letValue (.tuple [.bind "s4", .bind "c5"]) (u64AddStepExpr 4 "c4") <|
  .letValue (.tuple [.bind "s5", .bind "c6"]) (u64AddStepExpr 5 "c5") <|
  .letValue (.tuple [.bind "s6", .bind "c7"]) (u64AddStepExpr 6 "c6") <|
  .letValue (.tuple [.bind "s7", .bind "c8"]) (u64AddStepExpr 7 "c7") <|
  .tuple [.array [.var "s0", .var "s1", .var "s2", .var "s3",
                  .var "s4", .var "s5", .var "s6", .var "s7"], .var "c8"]

/-- Expected elaborated body of `UInt64::eq(a, b)`. -/
def u64EqBody : Aiur.Generic.Expr F :=
  .letValue (.array [.bind "a0", .bind "a1", .bind "a2", .bind "a3",
                     .bind "a4", .bind "a5", .bind "a6", .bind "a7"]) (.var "a") <|
  .letValue (.array [.bind "b0", .bind "b1", .bind "b2", .bind "b3",
                     .bind "b4", .bind "b5", .bind "b6", .bind "b7"]) (.var "b") <|
  .matchValue
    (.array
      [.binary .sub (u8f (.var "a0")) (u8f (.var "b0")),
       .binary .sub (u8f (.var "a1")) (u8f (.var "b1")),
       .binary .sub (u8f (.var "a2")) (u8f (.var "b2")),
       .binary .sub (u8f (.var "a3")) (u8f (.var "b3")),
       .binary .sub (u8f (.var "a4")) (u8f (.var "b4")),
       .binary .sub (u8f (.var "a5")) (u8f (.var "b5")),
       .binary .sub (u8f (.var "a6")) (u8f (.var "b6")),
       .binary .sub (u8f (.var "a7")) (u8f (.var "b7"))])
    [(.array (List.replicate 8 (.literal (0 : F))), .literal (1 : F)),
     (.wildcard, .literal (0 : F))]

/-- Computable checker verifying that a prepared `Generic.Source` contains the exact bodies
of `UInt64::from_fields`, `UInt64::add`, and `UInt64::eq`. -/
def checkU64ExtraFunctions (s : Generic.Source F) : Bool :=
  let checkFn (nm : String) (ps : List String) (body : Aiur.Generic.Expr F) : Bool :=
    match s.program.findFunction? nm with
    | some f => f.typeParams.isEmpty && (f.params.map Prod.fst == ps) && (f.body == body)
    | none => false
  checkFn "UInt64::from_fields" ["raw"] u64FromFieldsBody &&
  checkFn "UInt64::add" ["a", "b"] u64AddBody &&
  checkFn "UInt64::eq" ["a", "b"] u64EqBody

/-- Computable checker verifying that a prepared `Generic.Source` contains all 20
exact `UInt8`/`UInt64` library functions (the 17 core functions plus
`UInt64::from_fields`, `UInt64::add`, and `UInt64::eq`) and the `UInt8::BYTE_0` constant. -/
def checkU64Functions (s : Generic.Source F) : Bool :=
  let checkFn (nm : String) (ps : List String) (body : Aiur.Generic.Expr F) : Bool :=
    match s.program.findFunction? nm with
    | some f => f.typeParams.isEmpty && (f.params.map Prod.fst == ps) && (f.body == body)
    | none => false
  let checkByte0 : Bool :=
    match elaborateConst s.program "UInt8::BYTE_0" .field with
    | .ok p => (if checkU64ExtraFunctions s then p else .wildcard) == .literal (0 : F)
    | .error _ => false
  checkByte0 &&
  checkFn "UInt8::to_field" ["byte"] u8ToFieldBody &&
  checkFn "UInt8::from_fields" ["a", "b"] u8FromFieldsBody &&
  checkFn "UInt8::split_sum" ["sum"] u8SplitSumBody &&
  checkFn "UInt8::raw_and" ["a", "b"] u8RawAndBody &&
  checkFn "UInt8::raw_or" ["a", "b"] u8RawOrBody &&
  checkFn "UInt8::and" ["a", "b"] u8AndBody &&
  checkFn "UInt8::or" ["a", "b"] u8OrBody &&
  checkFn "UInt8::xor" ["a", "b"] u8XorBody &&
  checkFn "UInt64::to_field" ["x"] u64ToFieldBody &&
  checkFn "UInt64::from_field" ["value"] u64FromFieldBody &&
  checkFn "UInt64::is_zero" ["x"] u64IsZeroBody &&
  checkFn "UInt64::sub_with_borrow" ["a", "b"] u64SubWithBorrowBody &&
  checkFn "UInt64::mul_column" ["x"] u64MulColumnBody &&
  checkFn "UInt64::mul" ["a", "b"] u64MulBody &&
  checkFn "UInt64::and" ["a", "b"] (u64BitwiseBody "UInt8::and") &&
  checkFn "UInt64::or" ["a", "b"] (u64BitwiseBody "UInt8::or") &&
  checkFn "UInt64::xor" ["a", "b"] (u64BitwiseBody "UInt8::xor")


end IxCC.AiurBackend.Gadgets
