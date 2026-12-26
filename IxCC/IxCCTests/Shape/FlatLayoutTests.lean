import IxCC.Shape.FlatLayout
import IxCC.Shape.Proof.FlatLayout
import IxCCTests.GuardRunner

/-!
# Flat Value Layout Tests & Live `clang` C-ABI Differential Suite

Covers:
1. Axiom fences (`#guard_msgs in #print axioms`) on all soundness theorems in
   `IxCC.Shape.Proof.FlatLayout`.
2. Compile-time `#guard` tests for mixed scalar layouts, bounded enums, nested DAG structs
   (including out-of-order declaration indices), inline fixed-size arrays (`fixedArr`),
   tail padding, `flattenLeaves`, `flatCapOfClass` / `flatCellWords`, and negative controls
   (cycles, empty structs, zero-length arrays, invalid enums, oversized layouts > `maxCellWords`,
   and tampered/misaligned/overlapping `FlatLayout` records).
3. Live `clang` SysV x86-64 C-ABI differential test (`runClangDifferential : IO Unit`) verifying exact
   agreement on `sizeof` (`stride`), `_Alignof` (`align`), and every field `offsetof` across
   18 C structs.
-/

set_option autoImplicit false

set_option compiler.extract_closed false

namespace IxCCTests.Shape.FlatLayoutTests

open IxCC.Shape
open IxCC.Src (Width)

/-! ## 1. Axiom Fences -/

/-- info: 'IxCC.Shape.validateFlatLayout_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Shape.validateFlatLayout_sound

/--
info: 'IxCC.Shape.flattenLeaves_disjoint_aligned_inBounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxCC.Shape.flattenLeaves_disjoint_aligned_inBounds

/-- info: 'IxCC.Shape.flatCapOfClass_spec' depends on axioms: [propext] -/
#guard_msgs in
#print axioms IxCC.Shape.flatCapOfClass_spec

/-- info: 'IxCC.Shape.flatCellWords_le_classWords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Shape.flatCellWords_le_classWords

/--
info: 'IxCC.Shape.computeFlatLayout_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxCC.Shape.computeFlatLayout_valid

/--
info: 'IxCC.Shape.computeFlatEnv_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxCC.Shape.computeFlatEnv_valid

/-! ## 2. Compile-Time `#guard` Unit & Geometry Tests -/

private def tU8  : FlatFieldTy := .atom (.word .w8)
private def tU16 : FlatFieldTy := .atom (.word .w16)
private def tU32 : FlatFieldTy := .atom (.word .w32)
private def tU64 : FlatFieldTy := .atom (.word .w64)

-- Bounded enum sizing boundaries: 1..256 → 1B, 257..65536 → 2B, 65537..2^32 → 4B.
private def _guard_1 (_ : Unit) : Bool :=
  FlatAtom.bytes (.enum 1 1) == 1
private def _guard_2 (_ : Unit) : Bool :=
  FlatAtom.bytes (.enum 1 256) == 1
private def _guard_3 (_ : Unit) : Bool :=
  FlatAtom.bytes (.enum 1 257) == 2
private def _guard_4 (_ : Unit) : Bool :=
  FlatAtom.bytes (.enum 1 65536) == 2
private def _guard_5 (_ : Unit) : Bool :=
  FlatAtom.bytes (.enum 1 65537) == 4
private def _guard_6 (_ : Unit) : Bool :=
  FlatAtom.bytes (.enum 1 (2 ^ 32)) == 4
private def _guard_7 (_ : Unit) : Bool :=
  FlatAtom.valid (.enum 1 1) == true
private def _guard_8 (_ : Unit) : Bool :=
  FlatAtom.valid (.enum 1 (2 ^ 32)) == true
private def _guard_9 (_ : Unit) : Bool :=
  FlatAtom.valid (.enum 1 0) == false
private def _guard_10 (_ : Unit) : Bool :=
  FlatAtom.valid (.enum 1 (2 ^ 32 + 1)) == false

-- Tail padding checks.
private def flU64U8 : Option FlatLayout := computeFlatLayout [] [tU64, tU8]
private def _guard_11 (_ : Unit) : Bool :=
  (flU64U8.map fun fl => (fl.size, fl.align, fl.stride, fl.fields.map (·.offset))) ==
    some (9, 8, 16, [0, 8])

private def flU32U8 : Option FlatLayout := computeFlatLayout [] [tU32, tU8]
private def _guard_12 (_ : Unit) : Bool :=
  (flU32U8.map fun fl => (fl.size, fl.align, fl.stride, fl.fields.map (·.offset))) ==
    some (5, 4, 8, [0, 4])

private def flU16U8 : Option FlatLayout := computeFlatLayout [] [tU16, tU8]
private def _guard_13 (_ : Unit) : Bool :=
  (flU16U8.map fun fl => (fl.size, fl.align, fl.stride, fl.fields.map (·.offset))) ==
    some (3, 2, 4, [0, 2])

-- Interior + tail padding checks.
private def flMixed : Option FlatLayout :=
  computeFlatLayout [] [tU8, tU16, tU8, tU32, tU8, tU64, tU8]
private def _guard_14 (_ : Unit) : Bool :=
  (flMixed.map fun fl => (fl.size, fl.align, fl.stride, fl.fields.map (·.offset))) ==
    some (25, 8, 32, [0, 2, 4, 8, 12, 16, 24])

-- Out-of-order 3-level DAG + inline fixed arrays of scalars and nested structs:
--   decl 0 (Outer):  [u8, fixedArr (nested 2) 2, nested 1]
--   decl 1 (Inner):  [u32, u8]                        -> size=5, align=4, stride=8
--   decl 2 (Mid):    [u16, nested 1, fixedArr u8 3]   -> offs=[0, 4, 12], size=15, align=4, stride=16
-- Outer:
--   f0 (u8):               off=0,  sz=1,  al=1
--   f1 (fixedArr Mid 2):   off=4,  sz=32, al=4  (2 * stride 16)
--   f2 (Inner):            off=36, sz=8,  al=4
--   size=44, align=4, stride=44
private def dagDecls : List FlatStructDecl :=
  [ { fieldTys := [tU8, .fixedArr (.nested 2) 2, .nested 1] }
  , { fieldTys := [tU32, tU8] }
  , { fieldTys := [tU16, .nested 1, .fixedArr tU8 3] }
  ]

private def dagEnv : List (Option FlatLayout) := computeFlatEnv dagDecls

private def _guard_15 (_ : Unit) : Bool :=
  (dagEnv[1]?.join.map fun fl => (fl.size, fl.align, fl.stride, fl.fields.map (·.offset))) ==
    some (5, 4, 8, [0, 4])
private def _guard_16 (_ : Unit) : Bool :=
  (dagEnv[2]?.join.map fun fl => (fl.size, fl.align, fl.stride, fl.fields.map (·.offset))) ==
    some (15, 4, 16, [0, 4, 12])
private def _guard_17 (_ : Unit) : Bool :=
  (dagEnv[0]?.join.map fun fl => (fl.size, fl.align, fl.stride, fl.fields.map (·.offset))) ==
    some (44, 4, 44, [0, 4, 36])
private def _guard_18 (_ : Unit) : Bool :=
  (dagEnv[0]?.join.map fun fl => validateFlatLayoutAcyclic dagEnv fl) == some true
private def _guard_19 (_ : Unit) : Bool :=
  (dagEnv[1]?.join.map fun fl => validateFlatLayoutAcyclic dagEnv fl) == some true
private def _guard_20 (_ : Unit) : Bool :=
  (dagEnv[2]?.join.map fun fl => validateFlatLayoutAcyclic dagEnv fl) == some true

-- Inline fixed-size arrays: `Vector UInt8 32` + `Vector Inner 4` + 2D `fixedArr`.
private def arrDecls : List FlatStructDecl :=
  [ { fieldTys := [tU32, tU8] }
  , { fieldTys := [tU64, .fixedArr tU8 32, .fixedArr (.nested 0) 4, .fixedArr (.fixedArr tU16 3) 2] }
  ]
private def arrEnv : List (Option FlatLayout) := computeFlatEnv arrDecls
-- f0 u64: off=0, sz=8, al=8
-- f1 u8[32]: off=8, sz=32, al=1
-- f2 Inner[4]: off=40, sz=32, al=4
-- f3 u16[2][3]: off=72, sz=12, al=2
-- size=84, align=8, stride=88
private def _guard_21 (_ : Unit) : Bool :=
  (arrEnv[1]?.join.map fun fl => (fl.size, fl.align, fl.stride, fl.fields.map (·.offset))) ==
    some (84, 8, 88, [0, 8, 40, 72])

-- `flattenLeaves` exact byte-offset & atom verification on Outer (dagEnv[0]) at baseOff=0 and 64.
private def expectedOuterLeaves (base : Nat) : List (Nat × FlatAtom) :=
  [ (base + 0, .word .w8)
  -- Mid[0] at base + 4 (stride 16): u16@+0, Inner(u32@+4, u8@+8), u8[3]@+12,+13,+14
  , (base + 4, .word .w16)
  , (base + 8, .word .w32)
  , (base + 12, .word .w8)
  , (base + 16, .word .w8)
  , (base + 17, .word .w8)
  , (base + 18, .word .w8)
  -- Mid[1] at base + 20 (stride 16): u16@+0, Inner(u32@+4, u8@+8), u8[3]@+12,+13,+14
  , (base + 20, .word .w16)
  , (base + 24, .word .w32)
  , (base + 28, .word .w8)
  , (base + 32, .word .w8)
  , (base + 33, .word .w8)
  , (base + 34, .word .w8)
  -- Inner at base + 36: u32@+0, u8@+4
  , (base + 36, .word .w32)
  , (base + 40, .word .w8)
  ]

private def _guard_22 (_ : Unit) : Bool :=
  (dagEnv[0]?.join.map fun fl => flattenLeaves dagEnv fl 0) == some (expectedOuterLeaves 0)
private def _guard_23 (_ : Unit) : Bool :=
  (dagEnv[0]?.join.map fun fl => flattenLeaves dagEnv fl 64) == some (expectedOuterLeaves 64)

-- Flat AoS array geometry (`tagFlatArray`, `flatCellWords`, `flatCapOfClass`) across classes 3..71.
private def _guard_24 (_ : Unit) : Bool :=
  tagFlatArray == 0x7F06
private def _guard_25 (_ : Unit) : Bool :=
  (List.range 69).all fun k =>
    let cls := k + 3
    [1, 2, 3, 4, 8, 12, 16, 24, 32, 48, 64, 88].all fun stride =>
      let cap := flatCapOfClass stride cls
      stride * cap ≤ 8 * (IxCC.Rt.Rc.classWords cls - 3) &&
      flatCellWords stride cap ≤ IxCC.Rt.Rc.classWords cls

/-! ## 3. Negative Controls (Fail-Closed Rejection) -/

-- Empty struct rejected.
private def _guard_26 (_ : Unit) : Bool :=
  computeFlatLayout [] [] == none

-- Zero-length fixedArr rejected.
private def _guard_27 (_ : Unit) : Bool :=
  computeFlatLayout [] [.fixedArr tU8 0] == none

-- Invalid enum cardinality rejected.
private def _guard_28 (_ : Unit) : Bool :=
  computeFlatLayout [] [.atom (.enum 7 0)] == none
private def _guard_29 (_ : Unit) : Bool :=
  computeFlatLayout [] [.atom (.enum 7 (2 ^ 32 + 1))] == none

-- Self-cycle fails closed in `computeFlatEnv`.
private def _guard_30 (_ : Unit) : Bool :=
  computeFlatEnv [{ fieldTys := [.nested 0] }] == [none]

-- Mutual 2-cycle fails closed in `computeFlatEnv`, while independent acyclic sibling still resolves.
private def cyclicMixDecls : List FlatStructDecl :=
  [ { fieldTys := [tU8, .nested 1] }
  , { fieldTys := [tU16, .nested 0] }
  , { fieldTys := [tU32, tU8] }
  ]
private def _guard_31 (_ : Unit) : Bool :=
  (computeFlatEnv cyclicMixDecls)[0]? == some none
private def _guard_32 (_ : Unit) : Bool :=
  (computeFlatEnv cyclicMixDecls)[1]? == some none
private def _guard_33 (_ : Unit) : Bool :=
  ((computeFlatEnv cyclicMixDecls)[2]?.join.map (·.stride)) == some 8

-- Crafted cyclic env fails `validateFlatLayoutAcyclic`.
private def craftedCyclicLayout : FlatLayout :=
  { fields := [{ idx := 0, offset := 0, size := 8, align := 8, ty := .nested 0 }]
  , size := 8, align := 8, stride := 8 }
private def _guard_34 (_ : Unit) : Bool :=
  validateFlatLayoutAcyclic [some craftedCyclicLayout] craftedCyclicLayout == false

-- Over-sized layout exceeding `Rt.Rc.maxCellWords` fails closed in both calculator & validator.
private def oversizedTy : FlatFieldTy := .fixedArr tU64 IxCC.Rt.Rc.maxCellWords
private def _guard_35 (_ : Unit) : Bool :=
  computeFlatLayout [] [oversizedTy] == none
private def craftedOversized : FlatLayout :=
  { fields := [{ idx := 0, offset := 0, size := 8 * IxCC.Rt.Rc.maxCellWords, align := 8, ty := oversizedTy }]
  , size := 8 * IxCC.Rt.Rc.maxCellWords
  , align := 8
  , stride := 8 * IxCC.Rt.Rc.maxCellWords }
private def _guard_36 (_ : Unit) : Bool :=
  validateFlatLayout [] craftedOversized == false

-- Tampered `FlatLayout` records fail `validateFlatLayout`:
-- (a) zero size / empty fields
private def _guard_37 (_ : Unit) : Bool :=
  validateFlatLayout [] { fields := [], size := 0, align := 1, stride := 0 } == false
-- (b) misaligned field offset (`u32` at offset 2)
private def _guard_38 (_ : Unit) : Bool :=
  validateFlatLayout []
    { fields :=
        [ { idx := 0, offset := 0, size := 1, align := 1, ty := tU8 }
        , { idx := 1, offset := 2, size := 4, align := 4, ty := tU32 } ]
    , size := 6, align := 4, stride := 8 } == false
-- (c) overlapping fields (field 1 at offset 0 overlaps field 0 `[0, 4)`)
private def _guard_39 (_ : Unit) : Bool :=
  validateFlatLayout []
    { fields :=
        [ { idx := 0, offset := 0, size := 4, align := 4, ty := tU32 }
        , { idx := 1, offset := 0, size := 4, align := 4, ty := tU32 } ]
    , size := 4, align := 4, stride := 4 } == false
-- (d) tampered stride (missing tail padding: `size=9, align=8, stride=9`)
private def _guard_40 (_ : Unit) : Bool :=
  validateFlatLayout []
    { fields :=
        [ { idx := 0, offset := 0, size := 8, align := 8, ty := tU64 }
        , { idx := 1, offset := 8, size := 1, align := 1, ty := tU8 } ]
    , size := 9, align := 8, stride := 9 } == false
-- (e) invalid alignment (`align = 3` or `align = 16`)
private def _guard_41 (_ : Unit) : Bool :=
  validateFlatLayout []
    { fields := [{ idx := 0, offset := 0, size := 1, align := 1, ty := tU8 }]
    , size := 1, align := 3, stride := 3 } == false
private def _guard_42 (_ : Unit) : Bool :=
  validateFlatLayout []
    { fields := [{ idx := 0, offset := 0, size := 8, align := 8, ty := tU64 }]
    , size := 8, align := 16, stride := 16 } == false
-- (f) non-sequential field index
private def _guard_43 (_ : Unit) : Bool :=
  validateFlatLayout []
    { fields := [{ idx := 1, offset := 0, size := 4, align := 4, ty := tU32 }]
    , size := 4, align := 4, stride := 4 } == false

/-! ## 4. Live `clang` SysV x86-64 C-ABI Differential Harness (18 Structs) -/

private structure CStructSpec where
  name   : String
  fields : List (String × FlatFieldTy)

/-- Render a C declaration for one field (`name` with optional array suffixes). -/
private def renderCFieldDecl (structNames : List String) (fieldName : String) :
    FlatFieldTy → String
  | .atom (.word .w8) => s!"uint8_t {fieldName}"
  | .atom (.word .w16) => s!"uint16_t {fieldName}"
  | .atom (.word .w32) => s!"uint32_t {fieldName}"
  | .atom (.word .w64) => s!"uint64_t {fieldName}"
  | .atom (.enum _ n) =>
      let ty := if n ≤ 256 then "uint8_t" else if n ≤ 65536 then "uint16_t" else "uint32_t"
      s!"{ty} {fieldName}"
  | .nested d =>
      let nm := structNames[d]?.getD s!"S{d}"
      s!"struct {nm} {fieldName}"
  | .fixedArr elem len =>
      renderCFieldDecl structNames s!"{fieldName}[{len}]" elem

/-- Suite of 18 SysV x86-64 structs exercising every atom width, enums, interior padding,
tail padding, ascending/descending/zig-zag alignments, nested structs (up to 3 levels),
inline scalar arrays, inline arrays of tail-padded nested structs, and 2D arrays. -/
private def diffSuite : List CStructSpec :=
  [ -- 0: Single u8
    { name := "S0_U8", fields := [("a", tU8)] }
  , -- 1: Single u16
    { name := "S1_U16", fields := [("a", tU16)] }
  , -- 2: Single u32
    { name := "S2_U32", fields := [("a", tU32)] }
  , -- 3: Single u64
    { name := "S3_U64", fields := [("a", tU64)] }
  , -- 4: Tail padding u64 + u8
    { name := "S4_Tail64", fields := [("a", tU64), ("b", tU8)] }
  , -- 5: Tail padding u32 + u8
    { name := "S5_Tail32", fields := [("a", tU32), ("b", tU8)] }
  , -- 6: Tail padding u16 + u8
    { name := "S6_Tail16", fields := [("a", tU16), ("b", tU8)] }
  , -- 7: Ascending alignment u8, u16, u32, u64
    { name := "S7_Asc", fields := [("a", tU8), ("b", tU16), ("c", tU32), ("d", tU64)] }
  , -- 8: Descending alignment u64, u32, u16, u8
    { name := "S8_Desc", fields := [("a", tU64), ("b", tU32), ("c", tU16), ("d", tU8)] }
  , -- 9: Zig-zag mixed padding
    { name := "S9_ZigZag"
    , fields := [("a", tU8), ("b", tU64), ("c", tU8), ("d", tU32), ("e", tU8), ("f", tU16), ("g", tU8)] }
  , -- 10: Bounded enums (1B, 2B, 4B) interleaved with scalars
    { name := "S10_Enums"
    , fields :=
        [ ("e1", .atom (.enum 10 3))
        , ("e2", .atom (.enum 11 257))
        , ("b",  tU8)
        , ("e4", .atom (.enum 12 70000))
        , ("q",  tU64) ] }
  , -- 11: Inline byte array (32B key/digest) + u64 + trailing byte
    { name := "S11_DigestRec"
    , fields := [("tag", tU8), ("key", .fixedArr tU8 32), ("nonce", tU64), ("flag", tU8)] }
  , -- 12: Odd-length scalar arrays with alignment gaps
    { name := "S12_OddArrays"
    , fields := [("a", .fixedArr tU8 3), ("b", .fixedArr tU16 3), ("c", .fixedArr tU32 3), ("d", tU8)] }
  , -- 13: Nested tail-padded structs (level 2)
    { name := "S13_Nested2"
    , fields := [("head", tU8), ("s5", .nested 5), ("s6", .nested 6), ("s4", .nested 4), ("tail", tU8)] }
  , -- 14: Inline array of tail-padded nested structs (`S5_Tail32[4]`)
    { name := "S14_ArrOfStruct"
    , fields := [("hdr", tU16), ("items", .fixedArr (.nested 5) 4), ("end_b", tU8)] }
  , -- 15: 2D inline array + nested struct
    { name := "S15_Arr2D"
    , fields := [("k", tU8), ("mat", .fixedArr (.fixedArr tU16 3) 2), ("inner", .nested 6), ("z", tU64)] }
  , -- 16: 3-level nested DAG combining `S13_Nested2` and `S14_ArrOfStruct`
    { name := "S16_Deep3"
    , fields := [("p", tU8), ("m13", .nested 13), ("m14", .nested 14), ("q", tU16)] }
  , -- 17: Heterogeneous 2D array of nested structs (`S6_Tail16[2][3]`)
    { name := "S17_Arr2DStruct"
    , fields := [("lead", tU32), ("grid", .fixedArr (.fixedArr (.nested 6) 3) 2), ("fin", tU8)] }
  ]

private def genCSource (suite : List CStructSpec) : String :=
  let names := suite.map (·.name)
  let decls := suite.map fun s =>
    let fLines := s.fields.map fun (fn, ty) =>
      s!"  {renderCFieldDecl names fn ty};"
    s!"struct {s.name} \{\n" ++ String.intercalate "\n" fLines ++ "\n};\n"
  let prints := suite.map fun s =>
    let offPrints := s.fields.map fun (fn, _) =>
      s!"  printf(\" %zu\", offsetof(struct {s.name}, {fn}));"
    s!"  printf(\"{s.name} %zu %zu\", sizeof(struct {s.name}), _Alignof(struct {s.name}));\n" ++
    String.intercalate "\n" offPrints ++
    "\n  printf(\"\\n\");"
  "#include <stdint.h>\n#include <stddef.h>\n#include <stdalign.h>\n#include <stdio.h>\n\n" ++
  String.intercalate "\n" decls ++
  "\nint main(void) {\n" ++
  String.intercalate "\n" prints ++
  "\n  return 0;\n}\n"

/-- Check every flattened leaf for alignment, bounds, and strict byte-range disjointness. -/
private def checkLeavesRuntime (fl : FlatLayout) (leaves : List (Nat × FlatAtom)) : Bool :=
  let inBoundsAligned := leaves.all fun (off, a) =>
    off % a.bytes == 0 && off + a.bytes ≤ fl.stride
  let rec disjoint : List (Nat × FlatAtom) → Bool
    | [] | [_] => true
    | (o1, a1) :: (o2, a2) :: rest =>
        decide (o1 + a1.bytes ≤ o2) && disjoint ((o2, a2) :: rest)
  inBoundsAligned && disjoint leaves

/-- Parse one line `"<name> <sizeof> <alignof> <off0> <off1> ..."` emitted by the C probe. -/
private def parseLine (line : String) : Option (String × Nat × Nat × List Nat) :=
  match line.trimAscii.toString.splitOn " " |>.filter (· != "") with
  | nm :: szStr :: alStr :: offStrs =>
      match szStr.toNat?, alStr.toNat?, offStrs.mapM (·.toNat?) with
      | some sz, some al, some offs => some (nm, sz, al, offs)
      | _, _, _ => none
  | _ => none

/-- Entry point running the live `clang` SysV x86-64 differential suite against `computeFlatEnv`. -/
def runClangDifferential : IO Unit := do
  let workDir : System.FilePath := "/tmp/ixcc-flat-layout-diff"
  IO.FS.createDirAll workDir
  let cPath := workDir / "diff.c"
  let binPath := workDir / "diff_bin"
  IO.FS.writeFile cPath (genCSource diffSuite)
  let cc ← IO.Process.output
    { cmd := "clang"
    , args := #["-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", cPath.toString, "-o", binPath.toString] }
  if cc.exitCode != 0 then
    throw <| IO.userError s!"clang compilation failed ({cc.exitCode}):\n{cc.stderr}"
  let run ← IO.Process.output { cmd := binPath.toString, args := #[] }
  if run.exitCode != 0 then
    throw <| IO.userError s!"clang differential binary failed ({run.exitCode}):\n{run.stderr}"
  let lines := (run.stdout.splitOn "\n").filter (fun s => !s.trimAscii.toString.isEmpty)
  if lines.length != diffSuite.length then
    throw <| IO.userError s!"expected {diffSuite.length} lines from clang binary, got {lines.length}"
  let decls : List FlatStructDecl := diffSuite.map fun s => { fieldTys := s.fields.map Prod.snd }
  let env := computeFlatEnv decls
  let mut passed := 0
  let mut totalLeaves := 0
  for idx in List.range diffSuite.length do
    let some spec := diffSuite[idx]?
      | throw <| IO.userError s!"missing spec {idx}"
    let some line := lines[idx]?
      | throw <| IO.userError s!"missing output line {idx}"
    let some (cName, cSize, cAlign, cOffs) := parseLine line
      | throw <| IO.userError s!"failed to parse clang line: {line}"
    if cName != spec.name then
      throw <| IO.userError s!"name mismatch at {idx}: C={cName} Lean={spec.name}"
    let some (some fl) := env[idx]?
      | throw <| IO.userError s!"computeFlatEnv returned none for {spec.name}"
    if !validateFlatLayoutAcyclic env fl then
      throw <| IO.userError s!"validateFlatLayoutAcyclic failed for {spec.name}"
    let leanOffs := fl.fields.map (·.offset)
    if fl.stride != cSize || fl.align != cAlign || leanOffs != cOffs then
      throw <| IO.userError
        s!"C-ABI mismatch on {spec.name}:\n  Lean: stride={fl.stride} align={fl.align} offs={leanOffs}\n  Clang: sizeof={cSize} alignof={cAlign} offs={cOffs}"
    let leaves := flattenLeaves env fl 0
    if !checkLeavesRuntime fl leaves then
      throw <| IO.userError s!"flattenLeaves runtime check failed for {spec.name}"
    totalLeaves := totalLeaves + leaves.length
    passed := passed + 1
  IO.println s!"PASS: {passed}/{diffSuite.length} SysV x86-64 structs matched clang sizeof/_Alignof/offsetof bit-for-bit ({totalLeaves} flattened scalar leaves verified)."


/-- Compiled entry point for `tests-guards` (replaces elaboration-time `#guard`s). -/
def runChecks : IO (Nat × Nat) := do
  let r ← IxCCTests.GuardRunner.Runner.new "Shape.FlatLayoutTests"
  r.check "L67" (_guard_1 ())
  r.check "L68" (_guard_2 ())
  r.check "L69" (_guard_3 ())
  r.check "L70" (_guard_4 ())
  r.check "L71" (_guard_5 ())
  r.check "L72" (_guard_6 ())
  r.check "L73" (_guard_7 ())
  r.check "L74" (_guard_8 ())
  r.check "L75" (_guard_9 ())
  r.check "L76" (_guard_10 ())
  r.check "L80" (_guard_11 ())
  r.check "L84" (_guard_12 ())
  r.check "L88" (_guard_13 ())
  r.check "L94" (_guard_14 ())
  r.check "L114" (_guard_15 ())
  r.check "L116" (_guard_16 ())
  r.check "L118" (_guard_17 ())
  r.check "L120" (_guard_18 ())
  r.check "L121" (_guard_19 ())
  r.check "L122" (_guard_20 ())
  r.check "L135" (_guard_21 ())
  r.check "L160" (_guard_22 ())
  r.check "L161" (_guard_23 ())
  r.check "L164" (_guard_24 ())
  r.check "L165" (_guard_25 ())
  r.check "L175" (_guard_26 ())
  r.check "L178" (_guard_27 ())
  r.check "L181" (_guard_28 ())
  r.check "L182" (_guard_29 ())
  r.check "L185" (_guard_30 ())
  r.check "L193" (_guard_31 ())
  r.check "L194" (_guard_32 ())
  r.check "L195" (_guard_33 ())
  r.check "L201" (_guard_34 ())
  r.check "L205" (_guard_35 ())
  r.check "L211" (_guard_36 ())
  r.check "L215" (_guard_37 ())
  r.check "L217" (_guard_38 ())
  r.check "L223" (_guard_39 ())
  r.check "L229" (_guard_40 ())
  r.check "L235" (_guard_41 ())
  r.check "L238" (_guard_42 ())
  r.check "L242" (_guard_43 ())
  r.finish

end IxCCTests.Shape.FlatLayoutTests
