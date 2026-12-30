import LSpec
import IxCCAiur.Compression.AggrPairEntry
import IxCCAiur.DeadFieldErase
import IxCCAiur.InlineFuseCheck
import IxCCAiur.GuessLower
import IxCCAiur.Peephole
import IxCCAiur.World
import IxCCAiur.FuelErase
import IxCCAiur.TypedRep
import IxCCAiur.ConstFoldProof
import IxCCAiur.SplitFastpath
import IxCCAiur.PolyFunSpecialize
import IxCCAiur.InlineFuse
import IxCCAiur.TypedWorld
import IxCCAiur.ScalarGuard

/-! # Compiled LSpec Suite for Core Compiler Passes, World Checks, and `AggrPairEntry`

Migrated verbatim from inline `#guard` assertions across 14 production modules. -/

set_option autoImplicit false
set_option compiler.extract_closed false

namespace IxCCAiurTests.CompilerPassTests

namespace AggrPairEntrySection
open StarkWire AggregatePure AggrPairEntry

/-! ### Positive and Negative `#guard` Regression Controls -/

private def u64LenLE (n : Nat) : ByteList :=
  u64BytesOnto (u64BytesOfU32 n) .nil

private def mkTestAddr (b0 : Nat) : DigestBytes :=
  { d0 := { b0 := b0 % 256, b1 := 0, b2 := 0, b3 := 0, b4 := 0, b5 := 0, b6 := 0, b7 := 0 }
    d1 := u64Zero, d2 := u64Zero, d3 := u64Zero }

private def emptyPathsBytes : ByteList := u64LenLE 0

private def onePathBytes : ByteList :=
  byteListAppend (u64LenLE 1)
    (digestBytesOnto (mkTestAddr 3)
      (byteListAppend (u64LenLE 1) (.cons 1 .nil)))

private def twoSortedPathsBytes : ByteList :=
  byteListAppend (u64LenLE 2)
    (digestBytesOnto (mkTestAddr 1)
      (byteListAppend (u64LenLE 1)
        (.cons 1 (digestBytesOnto (mkTestAddr 2)
          (byteListAppend (u64LenLE 1) (.cons 1 .nil))))))

private def twoUnsortedPathsBytes : ByteList :=
  byteListAppend (u64LenLE 2)
    (digestBytesOnto (mkTestAddr 2)
      (byteListAppend (u64LenLE 1)
        (.cons 1 (digestBytesOnto (mkTestAddr 1)
          (byteListAppend (u64LenLE 1) (.cons 1 .nil))))))

-- Shape tag mapping and hint checks (positive and negative)

-- Structural path table decoding (positive and negative)

-- Entrypoint rejection controls (wrong shape hint, bad allowed blob, unsorted paths)
private def zeroDigest32 : Digest32Words :=
  { w0 := 0, w1 := 0, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }

def suite : LSpec.Spec := LSpec.describe "AggrPairEntry" do
  LSpec.itCheck "guard_001: Shape tag mapping and hint checks (positive and negative)" (fun () =>
    pairFlatShape 0 0 == 2 && pairFlatShape 0 1 == 3 &&
    pairFlatShape 1 0 == 4 && pairFlatShape 1 1 == 5
  )
  LSpec.itCheck "guard_002: Shape tag mapping and hint checks (positive and negative)" (fun () =>
    pairTreeShape 0 0 == 6 && pairTreeShape 0 1 == 7 &&
    pairTreeShape 1 0 == 8 && pairTreeShape 1 1 == 9
  )
  LSpec.itCheck "guard_003: Shape tag mapping and hint checks (positive and negative)" (fun () =>
    hintIs 2 (.cons 2 .nil) == true
  )
  LSpec.itCheck "guard_004: Shape tag mapping and hint checks (positive and negative)" (fun () =>
    hintIs 2 (.cons 3 .nil) == false
  )
  LSpec.itCheck "guard_005: Shape tag mapping and hint checks (positive and negative)" (fun () =>
    hintIs 2 .nil == false
  )
  LSpec.itCheck "guard_006: Shape tag mapping and hint checks (positive and negative)" (fun () =>
    hintIs 2 (.cons 2 (.cons 0 .nil)) == false
  )
  LSpec.itCheck "guard_007: Shape tag mapping and hint checks (positive and negative)" (fun () =>
    hintIs 9 (.cons 9 .nil) == true
  )
  LSpec.itCheck "guard_008: Shape tag mapping and hint checks (positive and negative)" (fun () =>
    hintIs 9 (.cons 5 .nil) == false
  )
  LSpec.itCheck "guard_009: Structural path table decoding (positive and negative)" (fun () =>
    (decodePaths emptyPathsBytes).isSome == true
  )
  LSpec.itCheck "guard_010: Structural path table decoding (positive and negative)" (fun () =>
    (decodePaths onePathBytes).isSome == true
  )
  LSpec.itCheck "guard_011: Structural path table decoding (positive and negative)" (fun () =>
    (decodePaths twoSortedPathsBytes).isSome == true
  )
  LSpec.itCheck "guard_012: Structural path table decoding (positive and negative)" (fun () =>
    (decodePaths twoUnsortedPathsBytes).isNone == true
  )
  LSpec.itCheck "guard_013: Structural path table decoding (positive and negative)" (fun () =>
    (decodePaths (byteListAppend emptyPathsBytes (.cons 0 .nil))).isNone == true
  )
  LSpec.itCheck "guard_014: Structural path table decoding (positive and negative)" (fun () =>
    (decodePaths .nil).isNone == true
  )
  LSpec.itCheck "guard_015: Entrypoint rejection controls (wrong shape hint, bad allowed blob, unsor" (fun () =>
         verifyPairFlatIxvmIxvm zeroDigest32 zeroDigest32
    .nil (.cons 3 .nil) .nil .nil .nil .nil .nil .nil .nil .nil .nil
    .nil .nil .nil .nil .nil .nil .nil .nil .nil == 0
  )
  LSpec.itCheck "guard_016: Entrypoint rejection controls (wrong shape hint, bad allowed blob, unsor" (fun () =>
         verifyPairFlatAggrAggr zeroDigest32 zeroDigest32
    .nil (.cons 5 .nil) .nil .nil .nil .nil .nil .nil .nil .nil .nil
    .nil .nil .nil .nil .nil .nil .nil .nil .nil == 0
  )
  LSpec.itCheck "guard_017: Entrypoint rejection controls (wrong shape hint, bad allowed blob, unsor" (fun () =>
         verifyPairTreeIxvmIxvm zeroDigest32 zeroDigest32
    .nil (.cons 6 .nil) .nil .nil .nil .nil .nil .nil .nil .nil .nil
    .nil .nil .nil .nil .nil .nil twoUnsortedPathsBytes == 0
  )
  LSpec.itCheck "guard_018: Entrypoint rejection controls (wrong shape hint, bad allowed blob, unsor" (fun () =>
         verifyPairTreeAggrAggr zeroDigest32 zeroDigest32
    .nil (.cons 9 .nil) .nil .nil .nil .nil .nil .nil .nil .nil .nil
    .nil .nil .nil .nil .nil .nil emptyPathsBytes == 0
  )

end AggrPairEntrySection

namespace DeadFieldEraseSection
open IxCC
open IxCC.Fir
open IxCC.Key (CtorKey)
open IxCC.AiurBackend.DeadFieldErase

private def testKnown : Lam.Known := {}
private def testDeadCtor : CtorInfo :=
  { key := .src 10, tag := 0, nobj := 1, fieldKinds := [.shared] }
private def testLivePairCtor : CtorInfo :=
  { key := .src 11, tag := 0, nobj := 2, fieldKinds := [.shared, .shared] }
private def testNullaryCtor : CtorInfo :=
  { key := .src 12, tag := 0, nobj := 0, fieldKinds := [] }

private def testIsDead : CtorKey → Nat → Bool :=
  fun k i => k == testDeadCtor.key && i == 0

private def mkTestFun (params : List Var) (body : Code) : Fun :=
  { key := default, params := params.map (·, .tobj), body }

private def mkTestProg (funs : List (FunId × Fun)) (exports : List FunId) : Program :=
  { funs := funs.foldl (init := .leaf) fun m (f, fd) => m.insert f fd
    size := funs.length
    exports
    ctors := []
    known := testKnown }

/-- S3-6 Bug 1 counterexample: variable `0` is bound to a flat literal, then shadowed
by a non-flat constructor and returned. Must fail both `exportsAreFlat` and `exportsDeadFree`. -/
private def progShadowBind : Program :=
  mkTestProg
    [(0, mkTestFun []
      (.bind 0 (.arg (.lit (.nat 42)))
        (.bind 0 (.ctor testDeadCtor [.lit (.nat 1)])
          (.ret (.var 0)))))]
    [0]


/-- S3-6 Bug 2 counterexample: variable `0` is flat in outer scope, then shadowed by
join-point parameter `0` to which a non-flat constructor is passed. Must fail both
`exportsAreFlat` and `exportsDeadFree`. -/
private def progShadowJp : Program :=
  mkTestProg
    [(0, mkTestFun []
      (.bind 0 (.arg (.lit (.nat 42)))
        (.jp 0 [0] false
          (.ret (.var 0))
          (.bind 1 (.ctor testDeadCtor [.lit (.nat 7)])
            (.jmp 0 [.var 1])))))]
    [0]


/-- S3-6 Bug 3 counterexample: 18-function tail-call chain (`f0 -> f1 -> ... -> f17`)
where `f17` returns a non-flat constructor. Exceeds the old fixed 16-iteration bound;
must fail both `exportsAreFlat` and `exportsDeadFree`. -/
private def progChain18 : Program :=
  let chainFuns : List (FunId × Fun) :=
    (List.range 17).map (fun i => (i, mkTestFun [] (.tcall (i + 1) []))) ++
    [(17, mkTestFun [] (.bind 0 (.ctor testDeadCtor [.lit (.nat 99)]) (.ret (.var 0))))]
  mkTestProg chainFuns [0]


/-- Positive flat-return regression check. -/
private def progFlatOk : Program :=
  mkTestProg
    [(0, mkTestFun [] (.bind 0 (.ctor testNullaryCtor []) (.ret (.var 0))))]
    [0]


/-- Positive structured-return check: internally builds a dead-field ctor (unused dead field),
returns a 2-field constructor whose fields are all live. Rejected by `exportsAreFlat`
(non-flat), accepted by `exportsDeadFree` and `eraseProgramDeadFree?`. -/
private def progStructLiveOk : Program :=
  mkTestProg
    [(0, mkTestFun [0]
      (.bind 1 (.ctor testDeadCtor [.var 0])
        (.bind 2 (.ctor testLivePairCtor [.var 0, .lit (.nat 1)])
          (.ret (.var 2)))))]
    [0]


/-- Negative indirect-escape check: identity helper `f1(x) := ret x` receives a dead-field
constructor from export `f0`. Must fail `exportsDeadFree` and `eraseProgramDeadFree?`. -/
private def progIndirectEscape : Program :=
  mkTestProg
    [(0, mkTestFun []
      (.bind 0 (.ctor testDeadCtor [.lit (.nat 5)])
        (.tcall 1 [.var 0]))),
     (1, mkTestFun [0] (.ret (.var 0)))]
    [0]


/-- Negative nested dead-field check: outer constructor has only live fields, but embeds a
constructor with a dead field. Must fail `exportsDeadFree`. -/
private def progNestedDead : Program :=
  mkTestProg
    [(0, mkTestFun []
      (.bind 0 (.ctor testDeadCtor [.lit (.nat 5)])
        (.bind 1 (.ctor testLivePairCtor [.lit (.nat 1), .var 0])
          (.ret (.var 1)))))]
    [0]


/-- Positive structured join-point check: join point passes a live-only structured value. -/
private def progJpLiveOk : Program :=
  mkTestProg
    [(0, mkTestFun []
      (.jp 0 [0] false
        (.ret (.var 0))
        (.bind 1 (.ctor testLivePairCtor [.lit (.nat 7), .lit (.nat 8)])
          (.jmp 0 [.var 1]))))]
    [0]

def suite : LSpec.Spec := LSpec.describe "DeadFieldErase" do
  LSpec.itCheck "guard_001" (fun () =>
    exportsAreFlat progShadowBind == false
  )
  LSpec.itCheck "guard_002" (fun () =>
    exportsDeadFree progShadowBind testIsDead == false
  )
  LSpec.itCheck "guard_003" (fun () =>
    exportsDeadFree progShadowBind (fun _ _ => false) == true
  )
  LSpec.itCheck "guard_004" (fun () =>
    exportsAreFlat progShadowJp == false
  )
  LSpec.itCheck "guard_005" (fun () =>
    exportsDeadFree progShadowJp testIsDead == false
  )
  LSpec.itCheck "guard_006" (fun () =>
    exportsDeadFree progShadowJp (fun _ _ => false) == true
  )
  LSpec.itCheck "guard_007" (fun () =>
    exportsAreFlat progChain18 == false
  )
  LSpec.itCheck "guard_008" (fun () =>
    exportsDeadFree progChain18 testIsDead == false
  )
  LSpec.itCheck "guard_009" (fun () =>
    exportsDeadFree progChain18 (fun _ _ => false) == true
  )
  LSpec.itCheck "guard_010" (fun () =>
    exportsAreFlat progFlatOk == true
  )
  LSpec.itCheck "guard_011" (fun () =>
    exportsDeadFree progFlatOk testIsDead == true
  )
  LSpec.itCheck "guard_012" (fun () =>
    exportsAreFlat progStructLiveOk == false
  )
  LSpec.itCheck "guard_013" (fun () =>
    exportsDeadFree progStructLiveOk testIsDead == true
  )
  LSpec.itCheck "guard_014" (fun () =>
    (eraseProgramDeadFree? progStructLiveOk testIsDead).isSome == true
  )
  LSpec.itCheck "guard_015" (fun () =>
    exportsDeadFree progIndirectEscape testIsDead == false
  )
  LSpec.itCheck "guard_016" (fun () =>
    (eraseProgramDeadFree? progIndirectEscape testIsDead).isNone == true
  )
  LSpec.itCheck "guard_017" (fun () =>
    exportsDeadFree progNestedDead testIsDead == false
  )
  LSpec.itCheck "guard_018" (fun () =>
    exportsAreFlat progJpLiveOk == false
  )
  LSpec.itCheck "guard_019" (fun () =>
    exportsDeadFree progJpLiveOk testIsDead == true
  )

end DeadFieldEraseSection

namespace InlineFuseCheckSection
open IxCC.AiurBackend
open IxCC.AiurBackend.Lower (Expr Pat Fn)
open IxCC.AiurBackend.InlineFuse
open IxCC.AiurBackend.InlineFuseProof

/-! ### Dynamic Side-Condition Unit Tests -/

private def exampleIxVMReader : Fn :=
  { name := "read_tag_demo"
    params := [("ch", .field), ("key", .array .field 32)]
    result := .field
    body := .call "IxVMIO::read_tag" (some []) [.var "ch", .var "key"] }

private def exampleU64ByteIndex : Fn :=
  { name := "u64_low_byte"
    params := [("a", TypedRep.u64Ty)]
    result := .field
    body := .call "UInt8::to_field" (some []) [.index (.var "a") 0] }

private def exampleU64Build : Fn :=
  { name := "u64_id_bytes"
    params := [("a", TypedRep.u64Ty)]
    result := TypedRep.u64Ty
    body := .array [.index (.var "a") 0, .index (.var "a") 1, .index (.var "a") 2, .index (.var "a") 3,
                    .index (.var "a") 4, .index (.var "a") 5, .index (.var "a") 6, .index (.var "a") 7] }

private def exampleExtraSigs : List (String × List Lower.Ty × Lower.Ty) :=
  [("IxVMIO::read_tag", [.field, .array .field 32], .field)]

def suite : LSpec.Spec := LSpec.describe "InlineFuseCheck" do
  LSpec.itCheck "guard_001" (fun () =>
    checkInlineFuseSideCond [] [exampleIncr, exampleLet, exampleCall, exampleSlice, exampleMatch]
  )
  LSpec.itCheck "guard_002" (fun () =>
    !checkInlineFuseSideCond [] [exampleIncr, exampleIncr]
  )
  LSpec.itCheck "guard_003" (fun () =>
    !checkInlineFuseSideCond [] [exampleShadow]
  )
  LSpec.itCheck "guard_004" (fun () =>
    !checkInlineFuseSideCond [] [examplePrefixed]
  )
  LSpec.itCheck "guard_005" (fun () =>
    !checkInlineFuseSideCond [] [exampleIllTyped]
  )
  LSpec.itCheck "guard_006" (fun () =>
    !checkInlineFuseSideCond [] [exampleBadHelper]
  )
  LSpec.itCheck "guard_007" (fun () =>
    !checkInlineFuseSideCond [] [exampleCall]
  )
  LSpec.itCheck "guard_008" (fun () => decide (
         tcInfer (fnSigsOf []) [] [("a", .array .field 4)] (.slice (.var "a") 1 (some 3)) =
    some (.array .field 2)
  ))
  LSpec.itCheck "guard_009" (fun () =>
    tcCheck (fnSigsOf []) [] [("a", .array .field 4)] (.slice (.var "a") 0 none) (.array .field 7)
  )
  LSpec.itCheck "guard_010" (fun () =>
    tcCheck (fnSigsOf []) [] [] (.array []) (.array .field 0)
  )
  LSpec.itCheck "guard_011" (fun () => decide (
    tcInfer (fnSigsOf []) [] [] (.array []) = none
  ))
  LSpec.itCheck "guard_012: Dynamic Side-Condition Unit Tests" (fun () =>
    !checkInlineFuseSideCond [] [exampleIxVMReader]
  )
  LSpec.itCheck "guard_013: Dynamic Side-Condition Unit Tests" (fun () =>
    !checkInlineFuseSideCond [] [exampleU64ByteIndex]
  )
  LSpec.itCheck "guard_014: Dynamic Side-Condition Unit Tests" (fun () =>
    !checkInlineFuseSideCond [] [exampleU64Build]
  )
  LSpec.itCheck "guard_015: Dynamic Side-Condition Unit Tests" (fun () =>
         checkInlineFuseSideCondDynamic exampleExtraSigs []
    [exampleIxVMReader, exampleU64ByteIndex, exampleU64Build, exampleIncr]
  )
  LSpec.itCheck "guard_016: Dynamic Side-Condition Unit Tests" (fun () =>
         !checkInlineFuseSideCondExceptDynamic ["IxVMIO::read_tag"] exampleExtraSigs []
    [exampleIxVMReader]
  )
  LSpec.itCheck "guard_017: Dynamic Side-Condition Unit Tests" (fun () =>
         checkInlineFuseSideCondExceptDynamic ["IxVM::verify_claim"] exampleExtraSigs []
    [exampleIxVMReader, exampleU64ByteIndex, exampleU64Build]
  )

end InlineFuseCheckSection

namespace GuessLowerSection
open IxCC.Fir (Program Fun FunId Var Arg Rhs Code Alt CtorInfo)
open IxCC.Key
open IxCC.Lam (Lit Prim)
open IxCC.Shape (Shape DataDecl)
open IxCC.AiurBackend.Lower (natLimit)
open IxCC.AiurBackend.GuessLower

def suite : LSpec.Spec := LSpec.describe "GuessLower" do
  LSpec.itCheck "guard_001: Certified 64-Bit Word / `USize` Normalization Pre-Pass" (fun () =>
    isSmallNatShape .nat == false
  )
  LSpec.itCheck "guard_002: Certified 64-Bit Word / `USize` Normalization Pre-Pass" (fun () =>
    isWord64Shape .nat == false
  )
  LSpec.itCheck "guard_003: Certified 64-Bit Word / `USize` Normalization Pre-Pass" (fun () =>
    isSmallNatShape (.natLt natLimit) == true
  )
  LSpec.itCheck "guard_004: Certified 64-Bit Word / `USize` Normalization Pre-Pass" (fun () =>
    isSmallNatShape (.natLt (natLimit + 1)) == false
  )
  LSpec.itCheck "guard_005: Certified 64-Bit Word / `USize` Normalization Pre-Pass" (fun () =>
    isSmallNatShape (.word .w8) == true
  )
  LSpec.itCheck "guard_006: Certified 64-Bit Word / `USize` Normalization Pre-Pass" (fun () =>
    isSmallNatShape (.word .w16) == true
  )
  LSpec.itCheck "guard_007: Certified 64-Bit Word / `USize` Normalization Pre-Pass" (fun () =>
    isSmallNatShape (.word .w32) == true
  )
  LSpec.itCheck "guard_008: Certified 64-Bit Word / `USize` Normalization Pre-Pass" (fun () =>
    isSmallNatShape (.word .w64) == false
  )
  LSpec.itCheck "guard_009: Certified 64-Bit Word / `USize` Normalization Pre-Pass" (fun () =>
    isWord64Shape (.natLt (2 ^ 64)) == true
  )
  LSpec.itCheck "guard_010: Certified 64-Bit Word / `USize` Normalization Pre-Pass" (fun () =>
    isWord64Shape (.natLt (2 ^ 64 + 1)) == false
  )
  LSpec.itCheck "guard_011: Certified 64-Bit Word / `USize` Normalization Pre-Pass" (fun () =>
    isWord64Shape (.word .w8) == true
  )
  LSpec.itCheck "guard_012: Certified 64-Bit Word / `USize` Normalization Pre-Pass" (fun () =>
    isWord64Shape (.word .w16) == true
  )
  LSpec.itCheck "guard_013: Certified 64-Bit Word / `USize` Normalization Pre-Pass" (fun () =>
    isWord64Shape (.word .w32) == true
  )
  LSpec.itCheck "guard_014: Certified 64-Bit Word / `USize` Normalization Pre-Pass" (fun () =>
    isWord64Shape (.word .w64) == true
  )
  LSpec.itCheck "guard_015: Guess Resolution, Wrapper Construction & Advice Manifest" (fun () =>
    allGuessesComplete [] == true
  )
  LSpec.itCheck "guard_016: Guess Resolution, Wrapper Construction & Advice Manifest" (fun () =>
         allGuessesComplete
    [{ fCId := 0, cCId := 1, thmCId := 2, compCId? := some 3,
       fFunId := 0, cFunId := 1, fName := "f0", cName := "f1",
       channel := "ixcc.guess.f0", adviceEntry := "f0",
       paramNames := [], paramReps := [], retRep := .irr,
       boolCheck := .objTrue "true", usesOpaque := false }] == true
  )
  LSpec.itCheck "guard_017: Guess Resolution, Wrapper Construction & Advice Manifest" (fun () =>
         allGuessesComplete
    [{ fCId := 0, cCId := 1, thmCId := 2, compCId? := none,
       fFunId := 0, cFunId := 1, fName := "f0", cName := "f1",
       channel := "ixcc.guess.f0", adviceEntry := "f0",
       paramNames := [], paramReps := [], retRep := .irr,
       boolCheck := .objTrue "true", usesOpaque := false }] == false
  )

end GuessLowerSection

namespace PeepholeSection
open IxCC.AiurBackend.Lower
open IxCC.AiurBackend.Peephole

/-! ## Compile-Time Sanity Guards (Blake3 `g` & Block Packing Patterns) -/


private def u32Lit (k : Nat) : Expr := callE "u32_of_field" [litE k]

-- Nested `add3` (left and right)

-- Nested `rotr16`, `rotr8`, `xor_rotr12`, `xor_rotr7`

-- ANF `let`-chain mirroring `TypedLower` output on Blake3 `g`:
-- `va = va + vb + mx; vd = rotr32 (vd ^^^ va) 16; vc = vc + vd; vb = rotr32 (vb ^^^ vc) 12; ...`
private def blake3GAnfSample : Expr :=
  letE "t0" (callE "UInt32::add" [vE "va", vE "vb"]) <|
  letE "va1" (callE "UInt32::add" [vE "t0", vE "mx"]) <|
  letE "x1" (callE "UInt32::xor" [vE "vd", vE "va1"]) <|
  letE "s1" (callE "u32_shr" [vE "x1", u32Lit 16]) <|
  letE "s2" (callE "u32_shl" [vE "x1", u32Lit 16]) <|
  letE "vd1" (callE "UInt32::or" [vE "s1", vE "s2"]) <|
  letE "vc1" (callE "UInt32::add" [vE "vc", vE "vd1"]) <|
  letE "x2" (callE "UInt32::xor" [vE "vb", vE "vc1"]) <|
  letE "c32" (u32Lit 32) <|
  letE "c12" (u32Lit 12) <|
  letE "c20" (callE "UInt32::sub" [vE "c32", vE "c12"]) <|
  letE "s3" (callE "u32_shr" [vE "x2", vE "c12"]) <|
  letE "s4" (callE "u32_shl" [vE "x2", vE "c20"]) <|
  letE "vb1" (callE "UInt32::or" [vE "s3", vE "s4"]) <|
  letE "t1" (callE "UInt32::add" [vE "va1", vE "vb1"]) <|
  letE "va2" (callE "UInt32::add" [vE "t1", vE "my"]) <|
  letE "x3" (callE "UInt32::xor" [vE "vd1", vE "va2"]) <|
  letE "s5" (callE "u32_shr" [vE "x3", u32Lit 8]) <|
  letE "s6" (callE "u32_shl" [vE "x3", u32Lit 24]) <|
  letE "vd2" (callE "UInt32::or" [vE "s5", vE "s6"]) <|
  letE "vc2" (callE "UInt32::add" [vE "vc1", vE "vd2"]) <|
  letE "x4" (callE "UInt32::xor" [vE "vb1", vE "vc2"]) <|
  letE "s7" (callE "u32_shr" [vE "x4", u32Lit 7]) <|
  letE "s8" (callE "u32_shl" [vE "x4", u32Lit 25]) <|
  letE "vb2" (callE "UInt32::or" [vE "s7", vE "s8"]) <|
  .tuple [vE "va2", vE "vb2", vE "vc2", vE "vd2"]


-- Constant byte shifts (`0`, `8`, `16`, `24`)

def suite : LSpec.Spec := LSpec.describe "Peephole" do
  LSpec.itCheck "guard_001: Nested `add3` (left and right)" (fun () =>
         rewriteExpr (callE "UInt32::add" [callE "UInt32::add" [vE "a", vE "b"], vE "c"]) ==
    callE "UInt32::add3" [vE "a", vE "b", vE "c"]
  )
  LSpec.itCheck "guard_002: Nested `add3` (left and right)" (fun () =>
         rewriteExpr (callE "UInt32::add" [vE "a", callE "UInt32::add" [vE "b", vE "c"]]) ==
    callE "UInt32::add3" [vE "a", vE "b", vE "c"]
  )
  LSpec.itCheck "guard_003: Nested `rotr16`, `rotr8`, `xor_rotr12`, `xor_rotr7`" (fun () =>
         rewriteExpr
    (callE "UInt32::or" [callE "u32_shr" [vE "x", u32Lit 16], callE "u32_shl" [vE "x", u32Lit 16]]) ==
    callE "UInt32::rotr16" [vE "x"]
  )
  LSpec.itCheck "guard_004: Nested `rotr16`, `rotr8`, `xor_rotr12`, `xor_rotr7`" (fun () =>
         rewriteExpr
    (callE "UInt32::or" [callE "u32_shr" [vE "x", u32Lit 8], callE "u32_shl" [vE "x", u32Lit 24]]) ==
    callE "UInt32::rotr8" [vE "x"]
  )
  LSpec.itCheck "guard_005: Nested `rotr16`, `rotr8`, `xor_rotr12`, `xor_rotr7`" (fun () =>
         rewriteExpr
    (callE "UInt32::or"
      [callE "u32_shr" [callE "UInt32::xor" [vE "a", vE "b"], u32Lit 12],
       callE "u32_shl" [callE "UInt32::xor" [vE "a", vE "b"], u32Lit 20]]) ==
    callE "UInt32::xor_rotr12" [vE "a", vE "b"]
  )
  LSpec.itCheck "guard_006: Nested `rotr16`, `rotr8`, `xor_rotr12`, `xor_rotr7`" (fun () =>
         rewriteExpr
    (callE "UInt32::or"
      [callE "u32_shr" [callE "UInt32::xor" [vE "a", vE "b"], u32Lit 7],
       callE "u32_shl" [callE "UInt32::xor" [vE "a", vE "b"], u32Lit 25]]) ==
    callE "UInt32::xor_rotr7" [vE "a", vE "b"]
  )
  LSpec.itCheck "guard_007: `va = va + vb + mx; vd = rotr32 (vd ^^^ va) 16; vc = vc + vd; vb = rotr3" (fun () =>
         countFused (rewriteExpr blake3GAnfSample) ==
    { add3 := 2, rotr8 := 1, rotr16 := 1, xorRotr7 := 1, xorRotr12 := 1,
      fromBytes := 0, remainingShr := 0, remainingShl := 0 }
  )
  LSpec.itCheck "guard_008: Constant byte shifts (`0`, `8`, `16`, `24`)" (fun () =>
    rewriteExpr (callE "u32_shr" [vE "w", u32Lit 0]) == vE "w"
  )
  LSpec.itCheck "guard_009: Constant byte shifts (`0`, `8`, `16`, `24`)" (fun () =>
    rewriteExpr (callE "u32_shl" [vE "w", u32Lit 0]) == vE "w"
  )
  LSpec.itCheck "guard_010: Constant byte shifts (`0`, `8`, `16`, `24`)" (fun () =>
    (countFused (rewriteExpr (callE "u32_shr" [vE "w", u32Lit 8]))).fromBytes == 1
  )
  LSpec.itCheck "guard_011: Constant byte shifts (`0`, `8`, `16`, `24`)" (fun () =>
    (countFused (rewriteExpr (callE "u32_shr" [vE "w", u32Lit 8]))).remainingShr == 0
  )
  LSpec.itCheck "guard_012: Constant byte shifts (`0`, `8`, `16`, `24`)" (fun () =>
    (countFused (rewriteExpr (callE "u32_shl" [vE "w", u32Lit 24]))).fromBytes == 1
  )
  LSpec.itCheck "guard_013: Constant byte shifts (`0`, `8`, `16`, `24`)" (fun () =>
    (countFused (rewriteExpr (callE "u32_shl" [vE "w", u32Lit 24]))).remainingShl == 0
  )

end PeepholeSection

namespace WorldSection
open Aiur Aiur.Generic Aiur.Library
open IxCC.AiurBackend.Lower IxCC.AiurBackend.Gadgets IxCC.AiurBackend.World

/-! ### Compile-Time `S6-04` Negative & Positive Controls -/


private abbrev ctrlF := Aiur.Library.U32.Goldilocks.F

private def ctrlFn : Fn :=
  { name := "f"
    params := [("x", objTy)]
    result := objTy
    body := .var "x" }

private def ctrlObjEnum : Aiur.Generic.EnumDecl :=
  { name := objName
    constructors := [
      { name := "N", fields := [.field] },
      { name := "E", fields := [] },
      { name := "S", fields := [bytesTy] }
    ] }

private def ctrlProg : Aiur.Generic.Program Nat :=
  { functions := [ctrlFn]
    enums := [bytesEnumDecl, ctrlObjEnum] }

private def mkCtrlSource (paramTy resTy : Aiur.Generic.Ty)
    (enums : List Aiur.Generic.EnumDecl) : Generic.Source ctrlF :=
  { program :=
      { functions := [{
          name := "Prog::f"
          params := [("x", paramTy)]
          result := resTy
          body := .var "x" }]
        enums := enums }
    tables := { functions := [] }
    tablesChecked := by rfl }

private def ctrlGoodEnums : List Aiur.Generic.EnumDecl :=
  [ { name := "Prog::Bytes"
      constructors := [
        { name := "Nil", fields := [] },
        { name := "Cons", fields := [.field, .ptr (.named "Prog::Bytes" [])] }
      ] },
    { name := "Prog::Obj"
      constructors := [
        { name := "N", fields := [.field] },
        { name := "E", fields := [] },
        { name := "S", fields := [.named "Prog::Bytes" []] }
      ] } ]

private def ctrlGoodSource : Generic.Source ctrlF :=
  mkCtrlSource (.named "Prog::Obj" []) (.named "Prog::Obj" []) ctrlGoodEnums

/-- Exact `S6-04` counterexample: `Prog::f` has parameter `("x", .named "WrongEnum" [])`
instead of `("x", .named "Prog::Obj" [])`. Legacy `checkFunction` returns `true`, while
`checkTypedFunction` catches the mismatch and returns `false`. -/
private def ctrlWrongParamSource : Generic.Source ctrlF :=
  mkCtrlSource (.named "WrongEnum" []) (.named "Prog::Obj" []) ctrlGoodEnums

/-- Counterexample with wrong return core type: legacy `checkFunction` returns `true`,
while `checkTypedFunction` returns `false`. -/
private def ctrlWrongResultSource : Generic.Source ctrlF :=
  mkCtrlSource (.named "Prog::Obj" []) .field ctrlGoodEnums

/-- Counterexample with missing `Prog::Obj` enum declaration. -/
private def ctrlMissingEnumSource : Generic.Source ctrlF :=
  mkCtrlSource (.named "Prog::Obj" []) (.named "Prog::Obj" [])
    [ { name := "Prog::Bytes"
        constructors := [
          { name := "Nil", fields := [] },
          { name := "Cons", fields := [.field, .ptr (.named "Prog::Bytes" [])] }
        ] } ]

/-- Counterexample with altered constructor field type on `Prog::Obj::N`. -/
private def ctrlAlteredEnumSource : Generic.Source ctrlF :=
  mkCtrlSource (.named "Prog::Obj" []) (.named "Prog::Obj" [])
    [ { name := "Prog::Bytes"
        constructors := [
          { name := "Nil", fields := [] },
          { name := "Cons", fields := [.field, .ptr (.named "Prog::Bytes" [])] }
        ] },
      { name := "Prog::Obj"
        constructors := [
          { name := "N", fields := [.tuple []] },
          { name := "E", fields := [] },
          { name := "S", fields := [.named "Prog::Bytes" []] }
        ] } ]

-- Positive controls

-- Negative controls demonstrating the exact S6-04 counterexamples



/-- Real-pipeline positive control: lowers a concrete `Fir.Program` (`f0(x) = x + 1`)
with `Lower.lowerProgram`, links it against `Aiur.Library.U64.templates`, runs
`Aiur.Modules.prepare`, and checks `checkU64FunctionsTyped`, `checkEnumDecls`, and
`checkTypedFunctions` on the real elaborated source. -/
private def smokeCheckLoweredTypedBase : String :=
  let firProg : IxCC.Fir.Program :=
    { funs := IxCC.Src.NatMap.ofList
        [(0, { key := .const 1 []
               params := [(0, .tobj)]
               body := .bind 1 (.prim .natAdd [.var 0, .lit (.nat 1)]) (.ret (.var 1))
               vars := 2
               joins := 0 })]
      size := 1
      ctors := []
      exports := [0]
      known := {} }
  match lowerProgram firProg with
  | .error e => s!"lower_error: {e}"
  | .ok prog =>
    let progMod : Aiur.Modules.Program Nat :=
      { modules := [{ name := moduleName, body := .definitions { program := prog } }] }
    let linked : Aiur.Modules.Program ctrlF :=
      (Aiur.Library.U64.templates.append progMod).toField ctrlF
    match Aiur.Modules.prepare linked ["Prog::main0"] with
    | .error e => s!"prepare_error: {e}"
    | .ok prep =>
      let s := prep.environment.source
      let sTamperU64Param : Generic.Source ctrlF :=
        { s with program := { s.program with functions := s.program.functions.map fun f =>
            if f.name == "UInt64::add" then
              { f with params := f.params.map fun (n, t) =>
                  if n == "a" then (n, .field) else (n, t) }
            else f } }
      let sTamperU64Ret : Generic.Source ctrlF :=
        { s with program := { s.program with functions := s.program.functions.map fun f =>
            if f.name == "UInt64::to_field" then { f with result := .tuple [] } else f } }
      if !checkU64FunctionsTyped s then "fail: checkU64FunctionsTyped"
      else if !checkEnumDecls s prog then "fail: checkEnumDecls"
      else if !checkTypedFunctions s prog then "fail: checkTypedFunctions"
      else if !checkU64Functions sTamperU64Param then "fail: tamper U64 param expected legacy true"
      else if checkU64FunctionsTyped sTamperU64Param then "fail: tamper U64 param passed typed"
      else if !checkU64Functions sTamperU64Ret then "fail: tamper U64 ret expected legacy true"
      else if checkU64FunctionsTyped sTamperU64Ret then "fail: tamper U64 ret passed typed"
      else "ok"

def suite : LSpec.Spec := LSpec.describe "World" do
  LSpec.itCheck "guard_001: Positive controls" (fun () =>
    checkFunction ctrlGoodSource ctrlFn == true
  )
  LSpec.itCheck "guard_002: Positive controls" (fun () =>
    checkTypedFunction ctrlGoodSource ctrlFn == true
  )
  LSpec.itCheck "guard_003: Positive controls" (fun () =>
    checkTypedFunctions ctrlGoodSource ctrlProg == true
  )
  LSpec.itCheck "guard_004: Positive controls" (fun () =>
    checkEnumDecls ctrlGoodSource ctrlProg == true
  )
  LSpec.itCheck "guard_005: Negative controls demonstrating the exact S6-04 counterexamples" (fun () =>
    checkFunction ctrlWrongParamSource ctrlFn == true
  )
  LSpec.itCheck "guard_006: Negative controls demonstrating the exact S6-04 counterexamples" (fun () =>
    checkTypedFunction ctrlWrongParamSource ctrlFn == false
  )
  LSpec.itCheck "guard_007: Negative controls demonstrating the exact S6-04 counterexamples" (fun () =>
    checkTypedFunctions ctrlWrongParamSource ctrlProg == false
  )
  LSpec.itCheck "guard_008: Negative controls demonstrating the exact S6-04 counterexamples" (fun () =>
    checkFunction ctrlWrongResultSource ctrlFn == true
  )
  LSpec.itCheck "guard_009: Negative controls demonstrating the exact S6-04 counterexamples" (fun () =>
    checkTypedFunction ctrlWrongResultSource ctrlFn == false
  )
  LSpec.itCheck "guard_010: Negative controls demonstrating the exact S6-04 counterexamples" (fun () =>
    checkEnumDecls ctrlMissingEnumSource ctrlProg == false
  )
  LSpec.itCheck "guard_011: Negative controls demonstrating the exact S6-04 counterexamples" (fun () =>
    checkEnumDecls ctrlAlteredEnumSource ctrlProg == false
  )
  LSpec.itCheck "guard_012: Negative controls demonstrating the exact S6-04 counterexamples" (fun () =>
    smokeCheckLoweredTypedBase == "ok"
  )

end WorldSection

namespace FuelEraseSection
open IxCC
open IxCC.Fir
open IxCC.AiurBackend.FuelErase

private def testKnown : Lam.Known :=
  { natZero := some (.src 0)
    natSucc := some (.src 1)
    boolFalse := some (.src 2)
    boolTrue := some (.src 3) }

private def testCtors : List Lam.CtorInfo :=
  [ { key := .src 0, tag := 0, arity := 0 }
  , { key := .src 1, tag := 1, arity := 1 }
  , { key := .src 2, tag := 0, arity := 0 }
  , { key := .src 3, tag := 1, arity := 0 } ]

private def testFalseInfo : CtorInfo :=
  { key := .src 2, tag := 0, nobj := 0, fieldKinds := [] }

private def testTrueInfo : CtorInfo :=
  { key := .src 3, tag := 1, nobj := 0, fieldKinds := [] }

/-- Synthetic fueled countdown parity checker + forwarding wrapper + external caller:
- `f0 (x)`: calls `f1 1000 x` (external caller with literal fuel `1000 ≥ 256`)
- `f1 (fuel, x)`: wrapper forwarding `fuel` to `f2 fuel x` (`FuelMode.pass`)
- `f2 (fuel, x)`: matches `fuel` (`0 => false`, `n+1 => if x == 0 then true else f2 n (x - 1)`) (`FuelMode.peel`) -/
private def testProg : Program :=
  let f0 : Fun := {
    key := .const 10 []
    params := [(0, .tobj)]
    body := .tcall 1 [.lit (.nat 1000), .var 0]
    vars := 1
  }
  let f1 : Fun := {
    key := .const 11 []
    params := [(0, .tobj), (1, .tobj)]
    body := .tcall 2 [.var 0, .var 1]
    vars := 2
  }
  let f2 : Fun := {
    key := .const 12 []
    params := [(0, .tobj), (1, .tobj)]
    body :=
      .case 0
        [ .mk (.src 0) (.bind 2 (.ctor testFalseInfo []) (.ret (.var 2)))
        , .mk (.src 1)
            (.bind 3 (.proj 0 (.src 1) 0)
              (.case 1
                [ .mk (.src 0) (.bind 4 (.ctor testTrueInfo []) (.ret (.var 4)))
                , .mk (.src 1)
                    (.bind 5 (.proj 1 (.src 1) 0)
                      (.tcall 2 [.var 3, .var 5])) ]
                none)) ]
        none
    vars := 6
  }
  { funs := Src.NatMap.ofList [(0, f0), (1, f1), (2, f2)]
    size := 3
    exports := [0]
    ctors := testCtors
    known := testKnown }

private def testPlan : FuelPlan :=
  Src.NatMap.ofList [(1, ⟨0, .pass⟩), (2, ⟨0, .peel⟩)]

-- Certified `eraseProgram?` accepts `testPlan` at `minFuel = 256` and rejects at `minFuel = 2000`.

-- Erased program strips fuel param from `f1` and `f2` and produces the exact same value on `f0(5)`.

-- Negative test: if `f2` returns `fuel` (uses it as data), `eraseProgram?` MUST reject fail-closed.
private def testBadProg : Program :=
  let f2Bad : Fun := {
    key := .const 12 []
    params := [(0, .tobj), (1, .tobj)]
    body :=
      .case 0
        [ .mk (.src 0) (.ret (.lit (.nat 0)))
        , .mk (.src 1) (.bind 3 (.proj 0 (.src 1) 0) (.ret (.var 3))) ]
        none
    vars := 4
  }
  { testProg with funs := testProg.funs.insert 2 f2Bad }


-- Trap-only checker rejects `testProg` (its 0-fuel arm returns `false`, not `.trap`).

-- Trap-only variant of `testProg`: `f2`'s 0-fuel arm is syntactically `.trap`.
private def testTrapProg : Program :=
  let f2Trap : Fun := {
    key := .const 12 []
    params := [(0, .tobj), (1, .tobj)]
    body :=
      .case 0
        [ .mk (.src 0) .trap
        , .mk (.src 1)
            (.bind 3 (.proj 0 (.src 1) 0)
              (.case 1
                [ .mk (.src 0) (.bind 4 (.ctor testTrueInfo []) (.ret (.var 4)))
                , .mk (.src 1)
                    (.bind 5 (.proj 1 (.src 1) 0)
                      (.tcall 2 [.var 3, .var 5])) ]
                none)) ]
        none
    vars := 6
  }
  { testProg with funs := testProg.funs.insert 2 f2Trap }

def suite : LSpec.Spec := LSpec.describe "FuelErase" do
  LSpec.itCheck "guard_001: Certified `eraseProgram?` accepts `testPlan` at `minFuel = 256` and reje" (fun () =>
    (eraseProgram? testProg testPlan 256 false).isSome == true
  )
  LSpec.itCheck "guard_002: Certified `eraseProgram?` accepts `testPlan` at `minFuel = 256` and reje" (fun () =>
    (eraseProgram? testProg testPlan 2000 false).isSome == false
  )
  LSpec.itCheck "guard_003: Erased program strips fuel param from `f1` and `f2` and produces the exa" (fun () =>
         (match eraseProgram? testProg testPlan 256 false with
    | some P' =>
      let ar1 := ((P'.fun? 1).map (·.params.length)).getD 99
      let ar2 := ((P'.fun? 2).map (·.params.length)).getD 99
      let rOrig := evalCall testProg 20 0 [.lit (.nat 5)]
      let rNew := evalCall P' 20 0 [.lit (.nat 5)]
      ar1 == 1 && ar2 == 1 &&
        (match rOrig, rNew with | .ok v1, .ok v2 => v1 == v2 | _, _ => false)
    | none => false) == true
  )
  LSpec.itCheck "guard_004: Negative test: if `f2` returns `fuel` (uses it as data), `eraseProgram?`" (fun () =>
    (eraseProgram? testBadProg testPlan 256 false).isSome == false
  )
  LSpec.itCheck "guard_005: Negative test: if `f2` returns `fuel` (uses it as data), `eraseProgram?`" (fun () =>
    checkEraseAtMinFuel testProg testPlan 256 == true
  )
  LSpec.itCheck "guard_006: Negative test: if `f2` returns `fuel` (uses it as data), `eraseProgram?`" (fun () =>
    checkEraseAtMinFuel testProg testPlan 1000 == true
  )
  LSpec.itCheck "guard_007: Negative test: if `f2` returns `fuel` (uses it as data), `eraseProgram?`" (fun () =>
    checkEraseAtMinFuel testProg testPlan minFuel55Bound == false
  )
  LSpec.itCheck "guard_008: Trap-only checker rejects `testProg` (its 0-fuel arm returns `false`, no" (fun () =>
    allZeroArmsTrap testProg testPlan == false
  )
  LSpec.itCheck "guard_009: Trap-only checker rejects `testProg` (its 0-fuel arm returns `false`, no" (fun () =>
    (eraseProgramTrapOnly? testProg testPlan 256).isSome == false
  )
  LSpec.itCheck "guard_010: Trap-only variant of `testProg`: `f2`'s 0-fuel arm is syntactically `.tr" (fun () =>
    allZeroArmsTrap testTrapProg testPlan == true
  )
  LSpec.itCheck "guard_011: Trap-only variant of `testProg`: `f2`'s 0-fuel arm is syntactically `.tr" (fun () =>
    (eraseProgramTrapOnly? testTrapProg testPlan 256).isSome == true
  )
  LSpec.itCheck "guard_012: Trap-only variant of `testProg`: `f2`'s 0-fuel arm is syntactically `.tr" (fun () =>
    (eraseProgram? testProg testPlan 2000 true).isSome == true
  )

end FuelEraseSection

namespace TypedRepSection
open IxCC.Fir
open IxCC.Key
open IxCC.AiurBackend.TypedRep

private def mkTestBinds : Nat → Code → Code
  | 0, tail => tail
  | n + 1, tail => .bind (n + 1) (.arg (.var 0)) (mkTestBinds n tail)

private def mkSingleStepK (j : JoinId) : Code :=
  mkTestBinds 27 (.case 0 [.mk (.src 0) (.ret (.var 0)), .mk (.src 1) (.jmp j [])] none)

private def mkSingleChain : Nat → Code
  | 0 => mkTestBinds 29 (.ret (.var 0))
  | d + 1 => .jp (d + 1) [] false (mkSingleChain d) (mkSingleStepK (d + 1))

private def mkTwoJumpK (j : JoinId) : Code :=
  .case 0 [.mk (.src 0) (.jmp j []), .mk (.src 1) (.jmp j [])] none

-- 1. Long single-jump chains break cleanly at `singleCap = 240` effective nodes and
--    immediately resume inlining outer 30-node steps instead of turning them into lockstep chips.

-- 2. Multi-arm switch jumping to a small 1-call / tail-call continuation inlines cleanly.

-- 3. 2-jump value-merge continuation (31 nodes, 1 call) inlines cleanly.

-- 4. Nested multi-jump chains never trigger transitive `k₁ × k₂` exponential blowup.

-- 5. Free jumps to outer join points and indirect jumps inside nested `.jp` bodies are rejected
--    for multi-jump inlining.

-- 6. Recursive join points, `SplitFastpath` wrappers, and wide `splitFastpath` bodies stay outlined.

-- 7. A huge non-inlined `SplitFastpath` cold wrapper inside a tiny 2-jump continuation counts as
--    a single call rather than inflating the outer continuation's effective size.

def suite : LSpec.Spec := LSpec.describe "TypedRep" do
  LSpec.itCheck "guard_001: immediately resume inlining outer 30-node steps instead of turning them " (fun () =>
    !(shouldInlineJp {} 9 false (mkSingleChain 8) (mkSingleStepK 9))
  )
  LSpec.itCheck "guard_002: immediately resume inlining outer 30-node steps instead of turning them " (fun () =>
    shouldInlineJp {} 10 false (mkSingleChain 9) (mkSingleStepK 10)
  )
  LSpec.itCheck "guard_003: 2. Multi-arm switch jumping to a small 1-call / tail-call continuation i" (fun () =>
         shouldInlineJp {} 0 false
    (.bind 1 (.call 1 [.var 0]) (.ret (.var 1)))
    (.case 0 [
      .mk (.src 0) (.jmp 0 []), .mk (.src 1) (.jmp 0 []),
      .mk (.src 2) (.jmp 0 []), .mk (.src 3) (.jmp 0 [])
    ] none)
  )
  LSpec.itCheck "guard_004: 3. 2-jump value-merge continuation (31 nodes, 1 call) inlines cleanly." (fun () =>
    shouldInlineJp {} 0 false (mkTestBinds 30 (.tcall 1 [.var 0])) (mkTwoJumpK 0)
  )
  LSpec.itCheck "guard_005: 4. Nested multi-jump chains never trigger transitive `k₁ × k₂` exponenti" (fun () =>
         !(shouldInlineJp {} 1 false
    (.jp 2 [] false (.tcall 1 [.var 0]) (mkTwoJumpK 2))
    (mkTwoJumpK 1))
  )
  LSpec.itCheck "guard_006: for multi-jump inlining." (fun () =>
    !(shouldInlineJp {} 1 false (.jmp 99 []) (mkTwoJumpK 1))
  )
  LSpec.itCheck "guard_007: for multi-jump inlining." (fun () =>
         !(shouldInlineJp {} 1 false
    (mkTestBinds 25 (.tcall 1 [.var 0]))
    (.jp 2 [] false (.jmp 1 [])
      (.case 0 [.mk (.src 0) (.jmp 2 []), .mk (.src 1) (.jmp 1 [])] none)))
  )
  LSpec.itCheck "guard_008: 6. Recursive join points, `SplitFastpath` wrappers, and wide `splitFastp" (fun () =>
    !(shouldInlineJp {} 0 true (.ret (.var 0)) (.jmp 0 []))
  )
  LSpec.itCheck "guard_009: 6. Recursive join points, `SplitFastpath` wrappers, and wide `splitFastp" (fun () =>
    !(shouldInlineJp {} 0 false (.ret (.var 0)) (.jmp 0 []))
  )
  LSpec.itCheck "guard_010: 6. Recursive join points, `SplitFastpath` wrappers, and wide `splitFastp" (fun () =>
    !(shouldInlineJp {} 0 false (mkTestBinds 30 (.ret (.var 0))) (mkSingleStepK 0) true)
  )
  LSpec.itCheck "guard_011: a single call rather than inflating the outer continuation's effective s" (fun () =>
         shouldInlineJp {} 1 false
    (.bind 1 (.arg (.var 0)) (.jp 9 [] false (mkTestBinds 300 (.ret (.var 0))) (.jmp 9 [])))
    (mkTwoJumpK 1)
  )

end TypedRepSection


namespace ConstFoldProofSection
open IxCC
open IxCC.Fir (Program Fun FunId Var JoinId Arg Rhs Code Alt CtorInfo)
open IxCC.Lam (Lit Prim)
open IxCC.Shape (Shape)
open IxCC.Fir.Shape (FunShapes)
open IxCC.AiurBackend.GuessLower (foldWord64Rhs)
open IxCC.AiurBackend.ConstFoldProof

private def sampleStrictFsh : FunShapes :=
  { params := [.natLt (2 ^ 64)]
    ret := .natLt (2 ^ 64)
    vars := (IxCC.Src.NatMap.leaf.insert 0 (Shape.natLt (2 ^ 64))).insert 1 (Shape.natLt (2 ^ 64)) }

private def sampleUnboundedFsh : FunShapes :=
  { params := [.nat]
    ret := .nat
    vars := (IxCC.Src.NatMap.leaf.insert 0 Shape.nat).insert 1 Shape.nat }

private def sampleModDropRhs : Rhs :=
  .prim .natMod [.var 0, .lit (.nat (2 ^ 64))]

-- Positive control: dropping `natMod · 2^64` on a strictly `< 2^64` variable passes `word64StrictRhsOk`.
-- Negative control: an unbounded `.nat` variable fails `isStrictWord64Arg` (and `isWord64Arg`,
-- so `foldWord64Rhs` never drops `natMod · 2^64` on it, leaving `word64StrictRhsOk = true`).
-- Positive/negative scoping controls:
-- Positive controls: small constant `natPow` / `natShl` (`2^32`, `1 <<< 32`) fold to `4294967296`.
-- Negative controls: oversized constant `natPow` / `natShl` (`≥ 2^56`) stay unfolded.

def suite : LSpec.Spec := LSpec.describe "ConstFoldProof" do
  LSpec.itCheck "guard_001: Positive control: dropping `natMod · 2^64` on a strictly `< 2^64` variab" (fun () =>
    word64StrictRhsOk sampleStrictFsh 1 sampleModDropRhs == true
  )
  LSpec.itCheck "guard_002: so `foldWord64Rhs` never drops `natMod · 2^64` on it, leaving `word64Str" (fun () =>
    isStrictWord64Arg sampleUnboundedFsh (.var 0) == false
  )
  LSpec.itCheck "guard_003: so `foldWord64Rhs` never drops `natMod · 2^64` on it, leaving `word64Str" (fun () =>
    foldWord64Rhs sampleUnboundedFsh 1 sampleModDropRhs != .arg (.var 0)
  )
  LSpec.itCheck "guard_004: so `foldWord64Rhs` never drops `natMod · 2^64` on it, leaving `word64Str" (fun () =>
    word64StrictRhsOk sampleUnboundedFsh 1 sampleModDropRhs == true
  )
  LSpec.itCheck "guard_005: Positive/negative scoping controls:" (fun () =>
    scopedCode [0] (.bind 1 sampleModDropRhs (.ret (.var 1))) == true
  )
  LSpec.itCheck "guard_006: Positive/negative scoping controls:" (fun () =>
    scopedCode [] (.bind 1 sampleModDropRhs (.ret (.var 1))) == false
  )
  LSpec.itCheck "guard_007: Positive controls: small constant `natPow` / `natShl` (`2^32`, `1 <<< 32" (fun () =>
         foldWord64Rhs sampleStrictFsh 1 (.prim .natPow [.lit (.nat 2), .lit (.nat 32)]) ==
    .arg (.lit (.nat 4294967296))
  )
  LSpec.itCheck "guard_008: Positive controls: small constant `natPow` / `natShl` (`2^32`, `1 <<< 32" (fun () =>
         foldWord64Rhs sampleStrictFsh 1 (.prim .natShl [.lit (.nat 1), .lit (.nat 32)]) ==
    .arg (.lit (.nat 4294967296))
  )
  LSpec.itCheck "guard_009: Negative controls: oversized constant `natPow` / `natShl` (`≥ 2^56`) sta" (fun () =>
         foldWord64Rhs sampleUnboundedFsh 1 (.prim .natPow [.lit (.nat 2), .lit (.nat 64)]) ==
    .prim .natPow [.lit (.nat 2), .lit (.nat 64)]
  )
  LSpec.itCheck "guard_010: Negative controls: oversized constant `natPow` / `natShl` (`≥ 2^56`) sta" (fun () =>
         foldWord64Rhs sampleUnboundedFsh 1 (.prim .natShl [.lit (.nat 1), .lit (.nat 64)]) ==
    .prim .natShl [.lit (.nat 1), .lit (.nat 64)]
  )

end ConstFoldProofSection

namespace SplitFastpathSection
open IxCC.Fir
open IxCC.Key (CtorKey)
open IxCC.AiurBackend
open IxCC.AiurBackend.SplitFastpath

private def mkCallChain : Nat → Code
  | 0 => .ret (.var 0)
  | n + 1 => .bind (n + 1) (.call 0 [.var n]) (mkCallChain n)

private def mkTestProg (body : Code) : Program :=
  let fd : Fun := { (default : Fun) with params := [(0, .word)], body := body }
  let base : Program := default
  { base with funs := base.funs.insert 0 fd, size := 1, exports := [0] }

-- 1. Medium bind chains (e.g. 200 sequential binds) are NOT sliced into lockstep join points.
private def testBindChainNotSplit : Bool :=
  let P := mkTestProg (mkCallChain 200)
  let (_, cnt) := runSplitFastpath P {}
  cnt == 0


-- 2. Early-exit 2-arm case (`| err => ret | ok => heavy` with `caseWeight > 960`) is NOT
--    auto-outlined even when `autoSplit = true`, preventing lockstep `.ok` continuation chains.
private def testEarlyExitNotAutoOutlined : Bool :=
  let body : Code := .case 0 [.mk (.src 0) (.ret (.var 0)), .mk (.src 1) (mkCallChain 200)] none
  let P := mkTestProg body
  let (_, cnt) := runSplitFastpath P {} 32 50 48 2400
  cnt == 0


-- 3. Genuinely huge multi-branch switch (`≥ 2` heavy arms > 360 weight, `caseWeight > 960`)
--    IS auto-outlined when `autoSplit = true` and passes `checkSplitProgram`.
private def testMultiHeavyAutoOutlined : Bool :=
  let body : Code :=
    .case 0 [.mk (.src 0) (mkCallChain 100), .mk (.src 1) (mkCallChain 100)] none
  let P := mkTestProg body
  let (P', cnt) := runSplitFastpath P {} 32 50 48 2400
  cnt == 2 && checkSplitProgram P P'


-- 4. Explicit `@[circuit_split_fastpath]` continues to outline cold arms and passes checker.
private def testExplicitStillSplits : Bool :=
  let body : Code :=
    .case 0 [.mk (.src 0) (.ret (.var 0)), .mk (.src 1) (mkCallChain 50)] none
  let P := mkTestProg body
  let sched : Schedule.CircuitSchedule := { byFun := [(0, { splitFastpath := true })] }
  let (P', cnt) := runSplitFastpath P sched
  cnt == 1 && checkSplitProgram P P'


-- 5. Dropping a function from `P.funs` is rejected by `checkSplitProgram` (S3-9 completeness check).
private def testDroppedFunRejected : Bool :=
  let P := mkTestProg (.ret (.var 0))
  let PEmpty : Program := { P with funs := .leaf }
  !checkSplitProgram P PEmpty

def suite : LSpec.Spec := LSpec.describe "SplitFastpath" do
  LSpec.itCheck "guard_001: 1. Medium bind chains (e.g. 200 sequential binds) are NOT sliced into lo" (fun () =>
    testBindChainNotSplit
  )
  LSpec.itCheck "guard_002: auto-outlined even when `autoSplit = true`, preventing lockstep `.ok` co" (fun () =>
    testEarlyExitNotAutoOutlined
  )
  LSpec.itCheck "guard_003: IS auto-outlined when `autoSplit = true` and passes `checkSplitProgram`." (fun () =>
    testMultiHeavyAutoOutlined
  )
  LSpec.itCheck "guard_004: 4. Explicit `@[circuit_split_fastpath]` continues to outline cold arms a" (fun () =>
    testExplicitStillSplits
  )
  LSpec.itCheck "guard_005: 5. Dropping a function from `P.funs` is rejected by `checkSplitProgram` " (fun () =>
    testDroppedFunRejected
  )

end SplitFastpathSection

namespace PolyFunSpecializeSection
open IxCC.Fir
open IxCC.Key (CtorKey)
open IxCC.Shape (Shape DataDecl)
open IxCC.Fir.Shape (ShapeCert)
open IxCC.AiurBackend.PolyFunSpecialize

/-! ## 4. Regression Guard Tests (`S3-2`) -/


private def testCtorA : CtorInfo :=
  { key := .src 10, tag := 0, nobj := 0, fieldKinds := [] }

private def testCtorB : CtorInfo :=
  { key := .src 11, tag := 1, nobj := 0, fieldKinds := [] }

private def testHelperFun : Fun :=
  { (default : Fun) with
    params := [(0, .obj)]
    body := .case 0
      [.mk (.src 10) (.ret (.lit (.nat 1))),
       .mk (.src 11) (.ret (.lit (.nat 2)))]
      none }

private def mkProg (fs : List (FunId × Fun)) (sz : Nat) (exps : List FunId) : Program :=
  let base : Program := default
  let m := fs.foldl (init := base.funs) fun acc (f, fd) => acc.insert f fd
  { base with funs := m, size := sz, exports := exps }

-- 1. Protected-caller chain regression (S3-2): export `0` calls helper `1` with `ctorA`
--    and calls protected function `2` (in `protectedFuns`, NOT in `exports`), which calls
--    helper `1` with `ctorB`. `trapConstCtorCaseArms` MUST scan `2`'s body so arm `ctorB`
--    of `1` is NOT trapped, and `checkConstCtorSummary` MUST reject claiming `1.0 = ctorA`.
private def testProtectedCallerNotTrapped : Bool :=
  let fMain : Fun :=
    { (default : Fun) with
      params := [(0, .obj)]
      body :=
        .bind 1 (.ctor testCtorA [])
          (.bind 2 (.call 1 [.var 1])
            (.tcall 2 [.var 0])) }
  let fProt : Fun :=
    { (default : Fun) with
      params := [(0, .obj)]
      body := .bind 1 (.ctor testCtorB []) (.tcall 1 [.var 1]) }
  let P := mkProg [(0, fMain), (1, testHelperFun), (2, fProt)] 3 [0]
  let prot : Std.HashSet FunId := ({} : Std.HashSet FunId).insert 2
  let (P', cnt) := trapConstCtorCaseArmsForTest P prot []
  let evalOk :=
    match evalCall P' 10 0 [.lit (.nat 0)] with
    | .ok (.lit (.nat 2)) => true
    | _ => false
  let unsoundSum : ConstCtorSummary := fun f i =>
    if f == 1 && i == 0 then some (.src 10) else none
  cnt == 0 && evalOk && !checkConstCtorSummary P unsoundSum


-- 2a. Non-converging chain with tight budget fails closed (returns `(P, 0)`) and never traps live arm.
private def mkDescendingChainProg (n : Nat) : Program := Id.run do
  -- `0` is helper matching `ctorA | ctorB`;
  -- `1` constructs `ctorB` and tail-calls `0`;
  -- `i` (`2 ≤ i < n - 1`) tail-calls `i - 1`;
  -- `n - 1` (export) calls `0` with `ctorA` then tail-calls `n - 2`.
  let f1 : Fun :=
    { (default : Fun) with
      params := []
      body := .bind 0 (.ctor testCtorB []) (.tcall 0 [.var 0]) }
  let mut fs : List (FunId × Fun) := [(0, testHelperFun), (1, f1)]
  for i in [2 : n - 1] do
    let fi : Fun := { (default : Fun) with params := [], body := .tcall (i - 1) [] }
    fs := (i, fi) :: fs
  let fMain : Fun :=
    { (default : Fun) with
      params := []
      body :=
        .bind 0 (.ctor testCtorA [])
          (.bind 1 (.call 0 [.var 0])
            (.tcall (n - 2) [])) }
  fs := (n - 1, fMain) :: fs
  return mkProg fs n [n - 1]

private def testNonConvergingSmallBudgetFailClosed : Bool :=
  let P := mkDescendingChainProg 6
  let (P', cnt) := trapConstCtorCaseArmsWithBudgetForTest P {} [] 2
  let evalOk :=
    match evalCall P' 20 5 [] with
    | .ok (.lit (.nat 2)) => true
    | _ => false
  cnt == 0 && evalOk


-- 2b. Descending chain exceeding default iteration cap (`256`) fails closed in `trapConstCtorCaseArms`.
private def testNonConvergingDefaultCapFailClosed : Bool :=
  let P := mkDescendingChainProg 262
  let (P', cnt) := trapConstCtorCaseArmsForTest P {} []
  let evalOk :=
    match evalCall P' 300 261 [] with
    | .ok (.lit (.nat 2)) => true
    | _ => false
  cnt == 0 && evalOk


-- 3. Valid constant-constructor dead-arm trapping passes `checkTrapDeadArmsProgram`,
--    and `checkConstCtorSummary` rejects non-`none` export parameter summaries.
private def testValidDeadArmCertified : Bool :=
  let fMain : Fun :=
    { (default : Fun) with
      params := [(0, .obj)]
      body := .bind 1 (.ctor testCtorA []) (.tcall 1 [.var 1]) }
  let P := mkProg [(0, fMain), (1, testHelperFun)] 2 [0]
  let (P', cnt) := trapConstCtorCaseArmsForTest P {} []
  let goodSum : ConstCtorSummary := fun f i =>
    if f == 1 && i == 0 then some (.src 10) else none
  let badExportSum : ConstCtorSummary := fun f i =>
    if f == 0 && i == 0 then some (.src 10) else none
  cnt == 1 &&
  checkTrapDeadArmsProgram P P' goodSum &&
  !checkConstCtorSummary P badExportSum


-- 4. Strict cloning checker `checkCloneProgramExact` accepts valid clones, rejects
--    arbitrary `.trap` replacement (unlike backward-only `checkCloneProgram`), and rejects
--    dangling call targets.
private def testStrictCloneChecker : Bool :=
  let fMain : Fun := { (default : Fun) with params := [(0, .obj)], body := .tcall 1 [.var 0] }
  let fHelp : Fun := { (default : Fun) with params := [(0, .obj)], body := .ret (.var 0) }
  let P := mkProg [(0, fMain), (1, fHelp)] 2 [0]
  let fMainCloned : Fun := { (default : Fun) with params := [(0, .obj)], body := .tcall 2 [.var 0] }
  let PClone := mkProg [(0, fMainCloned), (1, fHelp), (2, fHelp)] 3 [0]
  let origOf : Array FunId := #[0, 1, 1]
  let fHelpTrap : Fun := { fHelp with body := .trap }
  let PTrap := mkProg [(0, fMainCloned), (1, fHelp), (2, fHelpTrap)] 3 [0]
  let PDangling := mkProg [(0, fMainCloned), (1, fHelp)] 3 [0]
  checkCloneProgramExact P PClone origOf &&
  checkCloneProgram P PTrap origOf &&
  !checkCloneProgramExact P PTrap origOf &&
  !checkCloneProgramExact P PDangling origOf

def suite : LSpec.Spec := LSpec.describe "PolyFunSpecialize" do
  LSpec.itCheck "guard_001: of `1` is NOT trapped, and `checkConstCtorSummary` MUST reject claiming " (fun () =>
    testProtectedCallerNotTrapped
  )
  LSpec.itCheck "guard_002: `n - 1` (export) calls `0` with `ctorA` then tail-calls `n - 2`." (fun () =>
    testNonConvergingSmallBudgetFailClosed
  )
  LSpec.itCheck "guard_003: 2b. Descending chain exceeding default iteration cap (`256`) fails close" (fun () =>
    testNonConvergingDefaultCapFailClosed
  )
  LSpec.itCheck "guard_004: and `checkConstCtorSummary` rejects non-`none` export parameter summarie" (fun () =>
    testValidDeadArmCertified
  )
  LSpec.itCheck "guard_005: dangling call targets." (fun () =>
    testStrictCloneChecker
  )

end PolyFunSpecializeSection

namespace InlineFuseSection
open IxCC.AiurBackend.Lower (Expr Pat Fn)
open IxCC.AiurBackend.InlineFuse

def suite : LSpec.Spec := LSpec.describe "InlineFuse" do
  LSpec.itCheck "guard_001: `u32_of_field` (whose constant calls are matched directly by `Peephole.r" (fun () =>
    let jSeq : Fn :=
      { name := "j7_34", params := [("x", .field)], result := .field, isInline := false
        body := .binary .add (.var "x") (.literal 1) }
    let jCold : Fn :=
      { name := "j9_0", params := [("x", .field)], result := .field, isInline := false
        body := .binary .add (.var "x") (.literal 2) }
    let jRec : Fn :=
      { name := "j10_0", params := [("x", .field)], result := .field, isInline := false
        body := .call "j10_0" (some []) [.var "x"] }
    let caller : Fn :=
      { name := "f7", params := [("x", .field)], result := .field, isInline := false
        body := .matchValue (.var "x")
          [ (.literal 0, .call "j7_34" (some []) [.var "x"])
          , (.wildcard, .matchValue (.var "x")
              [ (.literal 1, .call "j9_0" (some []) [.var "x"])
              , (.literal 2, .call "j10_0" (some []) [.var "x"])
              , (.literal 3, .literal 3)
              , (.wildcard, .literal 0) ]) ] }
    let imap := buildInlineMap [caller, jSeq, jCold, jRec]
    let names := imap.map Prod.fst
    names.contains "j7_34" && !names.contains "j9_0" && !names.contains "j10_0" && !names.contains "f7"
  )
  LSpec.itCheck "guard_002: compound exponentially (`2^6`) under `optimizeFns`." (fun () =>
    let mkStage (nm next : String) : Fn :=
      { name := nm, params := [("x", .field)], result := .field, isInline := false
        body := .matchValue (.var "x")
          [ (.literal 0, .call next (some []) [.binary .add (.var "x") (.literal 1)])
          , (.wildcard, .call next (some []) [.binary .add (.var "x") (.literal 2)]) ] }
    let jLeaf : Fn :=
      { name := "j692_6", params := [("x", .field)], result := .field, isInline := false
        body := .binary .add (.var "x") (.literal 7) }
    let diamond : List Fn :=
      [ mkStage "j692_0" "j692_1", mkStage "j692_1" "j692_2", mkStage "j692_2" "j692_3"
      , mkStage "j692_3" "j692_4", mkStage "j692_4" "j692_5", mkStage "j692_5" "j692_6", jLeaf ]
    let imap := buildInlineMap diamond
    let names := imap.map Prod.fst
    -- Only the bottom leaf (`j692_6`) is eligible in round 1; branching diamond stages stay outlined.
    names == ["j692_6"]
  )
  LSpec.itCheck "guard_003: `*_fallback`) must NEVER be fused back into their fast-path wrapper even" (fun () =>
    let fastWrap : Fn :=
      { name := "f37", params := [("x", .field)], result := .field, isInline := false
        body := .matchValue (.var "x")
          [ (.literal 0, .literal 1)
          , (.wildcard, .call "f37_slow" (some []) [.var "x"]) ] }
    let slowFn : Fn :=
      { name := "f37_slow", params := [("x", .field)], result := .field, isInline := false
        body := .binary .add (.var "x") (.literal 42) }
    let fbFn : Fn :=
      { name := "f38_fallback", params := [("x", .field)], result := .field, isInline := false
        body := .binary .add (.var "x") (.literal 7) }
    let callerFb : Fn :=
      { name := "f38", params := [("x", .field)], result := .field, isInline := false
        body := .call "f38_fallback" (some []) [.var "x"] }
    let names := (buildInlineMap [fastWrap, slowFn, callerFb, fbFn]).map Prod.fst
    !names.contains "f37_slow" && !names.contains "f38_fallback"
  )
  LSpec.itCheck "guard_004: wide (`≥ 8`-arm) enum dispatchers and mutually-recursive `f*` helpers st" (fun () =>
    let rec mkChain : Nat → Expr → Expr
      | 0, acc => acc
      | n + 1, acc => mkChain n (.binary .add acc (.literal 1))
    let jHeavy : Fn :=
      { name := "j227_1", params := [("x", .field)], result := .field, isInline := false
        body := mkChain 70 (.var "x") }
    let jBranch : Fn :=
      { name := "j227_3", params := [("x", .field)], result := .field, isInline := false
        body := .matchValue (.var "x") [(.literal 0, .literal 1), (.wildcard, .literal 2)] }
    let jSmall : Fn :=
      { name := "j227_2", params := [("x", .field)], result := .field, isInline := false
        body := .binary .add (.var "x") (.literal 1) }
    let coldDisp : Fn :=
      { name := "j227_0", params := [("x", .field)], result := .field, isInline := false
        body := .matchValue (.var "x")
          [ (.literal 0, .call "j227_2" (some []) [.var "x"])
          , (.literal 1, .letValue (.bind "y") (.var "x") (.call "j227_3" (some []) [.var "y"]))
          , (.wildcard, .call "j227_1" (some []) [.var "x"]) ] }
    let pickFn : Fn :=
      { name := "f345", params := [("x", .field)], result := .field, isInline := false
        body := .matchValue (.var "x") [(.literal 0, .literal 1), (.wildcard, .literal 2)] }
    let wideFn : Fn :=
      { name := "f346", params := [("x", .field)], result := .field, isInline := false
        body := .matchValue (.var "x")
          [ (.literal 0, .literal 0), (.literal 1, .literal 1), (.literal 2, .literal 2)
          , (.literal 3, .literal 3), (.literal 4, .literal 4), (.literal 5, .literal 5)
          , (.literal 6, .literal 6), (.wildcard, .literal 7) ] }
    let mutA : Fn :=
      { name := "f347", params := [("x", .field)], result := .field, isInline := false
        body := .call "f348" (some []) [.var "x"] }
    let mutB : Fn :=
      { name := "f348", params := [("x", .field)], result := .field, isInline := false
        body := .call "f347" (some []) [.var "x"] }
    let lookupFn : Fn :=
      { name := "f73", params := [("x", .field)], result := .field, isInline := false
        body :=
          .call "f345" (some [])
            [.call "f345" (some [])
              [.call "f345" (some [])
                [.call "f345" (some []) [.call "f346" (some []) [.call "f347" (some []) [.var "x"]]]]]] }
    let names := (buildInlineMap [coldDisp, jHeavy, jBranch, jSmall, lookupFn, pickFn, wideFn, mutA, mutB]).map Prod.fst
    names.contains "j227_2" && !names.contains "j227_1" && !names.contains "j227_3" &&
      !names.contains "f345" && !names.contains "f346" && !names.contains "f347" && !names.contains "f348"
  )
  LSpec.itCheck "guard_005: cold arms stay outlined and empty `profileRows` preserves baseline behav" (fun () =>
    let rec addChain : Nat → Expr → Expr
      | 0, acc => acc
      | n + 1, acc => addChain n (.binary .add acc (.literal 1))
    let prof : Std.HashMap String Nat :=
      (({} : Std.HashMap String Nat).insert "Prog::f245" 100000)
        |>.insert "Prog::j245_490" 97000
        |>.insert "Prog::j245_491" 5000
        |>.insert "Prog::j245_492" 97000
    let jHot1 : Fn :=
      { name := "j245_490", params := [("x", .field)], result := .field, isInline := false
        body := .matchValue (.var "x") [(.literal 0, addChain 200 (.var "x")), (.wildcard, .literal 1)] }
    let jCold : Fn :=
      { name := "j245_491", params := [("x", .field)], result := .field, isInline := false
        body := .matchValue (.var "x") [(.literal 0, addChain 30 (.var "x")), (.wildcard, .literal 2)] }
    let jHot2 : Fn :=
      { name := "j245_492", params := [("x", .field)], result := .field, isInline := false
        body := addChain 140 (.var "x") }
    let parent : Fn :=
      { name := "f245", params := [("x", .field)], result := .field, isInline := false
        body := .matchValue (.var "x")
          [ (.literal 0, .call "j245_490" (some []) [.var "x"])
          , (.literal 1, .call "j245_491" (some []) [.var "x"])
          , (.literal 2, .call "j245_492" (some []) [.var "x"])
          , (.wildcard, .call "j245_492" (some []) [.literal 0]) ] }
    let baseNames := (buildInlineMap [parent, jHot1, jCold, jHot2]).map Prod.fst
    let pgoNames := (buildInlineMap [parent, jHot1, jCold, jHot2] (profileRows := prof)).map Prod.fst
    jpParentFid? "j245_490" == some "245" &&
      jpParentFid? "f245" == none &&
      isHotLockstepJp prof "j245_490" &&
      !isHotLockstepJp prof "j245_491" &&
      !isHotLockstepJp {} "j245_490" &&
      !baseNames.contains "j245_490" && !baseNames.contains "j245_491" && !baseNames.contains "j245_492" &&
      pgoNames.contains "j245_490" && !pgoNames.contains "j245_491" && pgoNames.contains "j245_492"
  )
  LSpec.itCheck "guard_006: hoistMatchTailCallM un-CPS hoists converging j* tail calls and rejects shadowed or multi-varying args" (fun () =>
    -- 1. Nested 2-level && convergence into `j10_1` (single varying arg + invariant env `env`).
    let nested : Expr :=
      .matchValue (.var "a")
        [ (.literal 0, .call "j10_1" (some []) [.var "env", .literal 0])
        , (.wildcard, .matchValue (.var "b")
            [ (.literal 0, .call "j10_1" (some []) [.var "env", .literal 0])
            , (.wildcard, .call "j10_1" (some []) [.var "env", .literal 1]) ]) ]
    let (nested', _) := (hoistMatchTailCallM nested).run 0
    let nestedHoisted :=
      match nested' with
      | .letValue (.bind _) (.matchValue (.var "a") _) (.call "j10_1" (some []) [.var "env", .var _]) => true
      | _ => false
    -- Count calls to `j10_1`: collapsed from 3 sites down to 1!
    let nestedCnt := (countCallsExpr {} nested').getD "j10_1" 0
    -- 2. 4-arm converging join point with peeled leading lets.
    let fourArm : Expr :=
      .matchValue (.var "tag")
        [ (.literal 0, .letValue (.bind "t0") (.binary .add (.var "x") (.literal 1))
            (.call "j20_1" (some []) [.var "env", .var "t0"]))
        , (.literal 1, .call "j20_1" (some []) [.var "env", .literal 2])
        , (.literal 2, .call "j20_1" (some []) [.var "env", .var "x"])
        , (.wildcard, .call "j20_1" (some []) [.var "env", .literal 3]) ]
    let (fourArm', _) := (hoistMatchTailCallM fourArm).run 0
    let fourArmCnt := (countCallsExpr {} fourArm').getD "j20_1" 0
    -- 3. 0-varying-arg convergence emits `.letValue .wildcard`.
    let zeroVar : Expr :=
      .matchValue (.var "c")
        [ (.literal 0, .letValue .wildcard (.builtin (.assertEq (IxCC.AiurBackend.Lower.assertion "z")) [.var "x", .literal 0])
            (.call "j30_1" (some []) [.var "env", .literal 7]))
        , (.wildcard, .call "j30_1" (some []) [.var "env", .literal 7]) ]
    let (zeroVar', cZero) := (hoistMatchTailCallM zeroVar).run 5
    let zeroVarOk :=
      cZero == 5 &&
      match zeroVar' with
      | .letValue .wildcard (.matchValue (.var "c") _) (.call "j30_1" (some []) [.var "env", .literal 7]) => true
      | _ => false
    -- 4. Negative control: invariant arg shadowed by peeled let in one arm must NOT hoist.
    let shadowed : Expr :=
      .matchValue (.var "c")
        [ (.literal 0, .letValue (.bind "env") (.literal 9)
            (.call "j40_1" (some []) [.var "env", .literal 1]))
        , (.wildcard, .call "j40_1" (some []) [.var "env", .literal 2]) ]
    let (shadowed', _) := (hoistMatchTailCallM shadowed).run 0
    let shadowedUnchanged := (countCallsExpr {} shadowed').getD "j40_1" 0 == 2
    -- 5. Negative control: 2 varying arguments must NOT hoist.
    let twoVary : Expr :=
      .matchValue (.var "c")
        [ (.literal 0, .call "j50_1" (some []) [.literal 1, .literal 2])
        , (.wildcard, .call "j50_1" (some []) [.literal 3, .literal 4]) ]
    let (twoVary', _) := (hoistMatchTailCallM twoVary).run 0
    let twoVaryUnchanged := (countCallsExpr {} twoVary').getD "j50_1" 0 == 2
    nestedHoisted && nestedCnt == 1 && fourArmCnt == 1 && zeroVarOk &&
      shadowedUnchanged && twoVaryUnchanged
  )
  LSpec.itCheck "guard_007: caller-relative lockstep fusion and 2-arm cold outlining" (fun () =>
    let mkBranchBody (v : String) : Expr :=
      .matchValue (.var v)
        [ (.literal 0, .binary .add (.var v) (.literal 1))
        , (.wildcard, .binary .mul (.var v) (.literal 3)) ]
    let fns : List Fn :=
      [ { name := "f652", params := [("c", .field), ("x", .field)], result := .field, isInline := false
          body := .matchValue (.var "c")
            [ (.literal 0, .call "j652_1" (some []) [.var "x"])
            , (.wildcard, .call "j652_2" (some []) [.var "x"]) ] }
      , { name := "j652_1", params := [("x", .field)], result := .field, isInline := false
          body := .matchValue (.var "x")
            [ (.literal 0, .literal 0)
            , (.wildcard, .call "j652_3" (some []) [.var "x"]) ] }
      , { name := "j652_2", params := [("x", .field)], result := .field, isInline := false
          body := .letValue (.bind "a") (.binary .add (.var "x") (.literal 1)) <|
                  .letValue (.bind "b") (.binary .add (.var "a") (.literal 2)) <|
                  .letValue (.bind "d") (.binary .add (.var "b") (.literal 3)) <|
                  .letValue (.bind "e") (.binary .add (.var "d") (.literal 4)) <|
                  mkBranchBody "e" }
      , { name := "j652_3", params := [("x", .field)], result := .field, isInline := false
          body := mkBranchBody "x" } ]
    let prof : Std.HashMap String Nat :=
      ({} : Std.HashMap String Nat)
        |>.insert "Prog::f652" 2000000
        |>.insert "Prog::j652_1" 200000
        |>.insert "Prog::j652_2" 30000
        |>.insert "Prog::j652_3" 195000
    let imap := buildInlineMap fns (profileRows := prof)
    let inlNames := imap.map Prod.fst
    -- `j652_3` (195k / 200k = 97.5% of unique caller `j652_1`, >= 40k) fuses via caller-relative lockstep!
    -- `j652_2` (30k / 2M = 1.5% < 5% of `f652`, branching 2-arm) stays outlined!
    inlNames.contains "j652_3" && !inlNames.contains "j652_2"
  )
  LSpec.itCheck "guard_008: PGO cold-parent single-caller j* fusion across 4-arm switches while isolating hot parents" (fun () =>
    let rec addChainCold : Nat → Expr → Expr
      | 0, acc => acc
      | n + 1, acc => addChainCold n (.binary .add acc (.literal 1))
    let mkBranch (v : String) : Expr :=
      .matchValue (.var v) [(.literal 0, addChainCold 20 (.var v)), (.wildcard, .literal 1)]
    let fns : List Fn :=
      [ { name := "f700", params := [("x", .field)], result := .field, isInline := false
          body := .matchValue (.var "x")
            [ (.literal 0, .call "j700_1" (some []) [.var "x"])
            , (.literal 1, .call "j700_2" (some []) [.var "x"])
            , (.literal 2, .call "j700_2" (some []) [.var "x"])
            , (.wildcard, .literal 0) ] }
      , { name := "j700_1", params := [("x", .field)], result := .field, isInline := false
          body := mkBranch "x" }
      , { name := "j700_2", params := [("x", .field)], result := .field, isInline := false
          body := mkBranch "x" } ]
    let coldProf : Std.HashMap String Nat :=
      ({} : Std.HashMap String Nat)
        |>.insert "Prog::f700" 12000
        |>.insert "Prog::j700_1" 3000
        |>.insert "Prog::j700_2" 4000
    let hotProf : Std.HashMap String Nat :=
      ({} : Std.HashMap String Nat)
        |>.insert "Prog::f700" 500000
        |>.insert "Prog::j700_1" 3000
        |>.insert "Prog::j700_2" 4000
    let coldInl := (buildInlineMap fns (profileRows := coldProf)).map Prod.fst
    let hotInl := (buildInlineMap fns (profileRows := hotProf)).map Prod.fst
    -- Under a cold parent (`12k < 65536`), single-caller `j700_1` fuses while 2-call `j700_2` stays outlined.
    -- Under a hot parent (`500k >= 65536`), `j700_1` stays outlined (no hot-path bloat).
    coldInl.contains "j700_1" && !coldInl.contains "j700_2" && !hotInl.contains "j700_1"
  )

end InlineFuseSection

namespace TypedWorldSection
open Aiur Aiur.Generic Aiur.Library
open IxCC.AiurBackend
open IxCC.AiurBackend.Lower IxCC.AiurBackend.World IxCC.AiurBackend.TypedWorld

/-! ### Compile-Time Real-Library Positive & Negative Controls (`S6-04`) -/


private abbrev goldF := Aiur.Library.U32.Goldilocks.F

/-- Real-library positive + negative control on prepared
`UInt8 + UInt32 + UInt64` over `Goldilocks.F`:
1. Proves `checkU32FunctionsTyped s = true` and `checkU64FunctionsTyped s = true`
   on the REAL prepared libraries (ZERO vacuity!).
2. Proves tampering a parameter type of `UInt32::add`, a return type of
   `UInt32::compact`, or a parameter type of `UInt8::join4` still passes legacy
   `checkU32Functions = true` yet FAILS `checkU32FunctionsTyped = false`. -/
private def smokeCheckU32U64Typed : String :=
  let entryMod : Aiur.Modules.Program Nat :=
    { modules := [{
        name := "Prog"
        body := .definitions { program := {
          functions := [{
            name := "main"
            params := [("x", .field)]
            result := .field
            isInline := false
            body :=
              letE "w32" (callE "UInt32::from_field" [vE "x"]) <|
              letE "w64" (callE "UInt64::from_field"
                [callE "UInt32::compact_field" [callE "UInt32::compact" [vE "w32"]]]) <|
              callE "UInt64::to_field" [vE "w64"]
          }]
        }}
      }] }
  let prog : Aiur.Modules.Program goldF :=
    (((Aiur.Library.U8.templates.append Aiur.Library.U32.declarations).append
        Aiur.Library.U64.declarations).append entryMod).toField goldF
  match Aiur.Modules.prepare prog ["Prog::main"] with
  | .error e => s!"prepare_error: {e}"
  | .ok prep =>
    let s := prep.environment.source
    let sTamperU32AddParam : Generic.Source goldF :=
      { s with program := { s.program with functions := s.program.functions.map fun f =>
          if f.name == "UInt32::add" then
            { f with params := f.params.map fun (n, t) =>
                if n == "a" then (n, .field) else (n, t) }
          else f } }
    let sTamperU32CompactRet : Generic.Source goldF :=
      { s with program := { s.program with functions := s.program.functions.map fun f =>
          if f.name == "UInt32::compact" then { f with result := .tuple [] } else f } }
    let sTamperU8Join4Param : Generic.Source goldF :=
      { s with program := { s.program with functions := s.program.functions.map fun f =>
          if f.name == "UInt8::join4" then
            { f with params := f.params.map fun (n, t) =>
                if n == "high" then (n, .field) else (n, t) }
          else f } }
    if !checkU32FunctionsTyped s then "fail: checkU32FunctionsTyped"
    else if !checkU64FunctionsTyped s then "fail: checkU64FunctionsTyped"
    else if !checkU32Functions sTamperU32AddParam then "fail: tamper U32::add expected legacy true"
    else if checkU32FunctionsTyped sTamperU32AddParam then "fail: tamper U32::add passed typed"
    else if !checkU32Functions sTamperU32CompactRet then "fail: tamper U32::compact expected legacy true"
    else if checkU32FunctionsTyped sTamperU32CompactRet then "fail: tamper U32::compact passed typed"
    else if !checkU32Functions sTamperU8Join4Param then "fail: tamper U8::join4 expected legacy true"
    else if checkU32FunctionsTyped sTamperU8Join4Param then "fail: tamper U8::join4 passed typed"
    else "ok"


/-- Real `TypedLower.lowerProgram` → `TypedLower.linkedProgram` →
`Aiur.Modules.prepare` positive + negative controls for `checkTypedWorldFull`
at both tier `.none` (with dedicated enum `E0`) and tier `.byte256` (256-row
`U8Byte::check` table). -/
private def smokeCheckTypedWorldFull : String :=
  -- Tier `.none` with dedicated enum `E0` (Bool)
  let firEnum : IxCC.Fir.Program :=
    { funs := IxCC.Src.NatMap.ofList
        [(0, { key := .const 1 []
               params := [(0, .tobj)]
               body := .bind 1 (.ctor { key := .src 1, tag := 1, nobj := 0, fieldKinds := [] } []) (.ret (.var 1))
               vars := 2
               joins := 0 })]
      size := 1
      ctors :=
        [ { key := .src 0, tag := 0, arity := 0 },
          { key := .src 1, tag := 1, arity := 0 } ]
      exports := [0]
      known := {} }
  let certEnum : IxCC.Fir.Shape.ShapeCert :=
    { enums := [(0, [.src 0, .src 1])]
      datas := []
      funs := IxCC.Src.NatMap.ofList
        [(0, { params := [.nat], ret := .enum 0,
               vars := IxCC.Src.NatMap.ofList [(0, .nat), (1, .enum 0)] })] }
  -- Tier `.byte256` with `natAdd`
  let firAdd : IxCC.Fir.Program :=
    { funs := IxCC.Src.NatMap.ofList
        [(0, { key := .const 2 []
               params := [(0, .tobj)]
               body := .bind 1 (.prim .natAdd [.var 0, .lit (.nat 1)]) (.ret (.var 1))
               vars := 2
               joins := 0 })]
      size := 1
      ctors := []
      exports := [0]
      known := {} }
  let certAdd : IxCC.Fir.Shape.ShapeCert :=
    { enums := []
      datas := []
      funs := IxCC.Src.NatMap.ofList
        [(0, { params := [.nat], ret := .nat,
               vars := IxCC.Src.NatMap.ofList [(0, .nat), (1, .nat)] })] }
  match TypedLower.lowerProgram firEnum certEnum, TypedLower.lowerProgram firAdd certAdd with
  | .error e, _ => s!"lower_enum_error: {e}"
  | _, .error e => s!"lower_add_error: {e}"
  | .ok lpEnum, .ok lpAdd =>
    match Aiur.Modules.prepare (TypedLower.linkedProgram goldF lpEnum) ["Prog::main0"],
          Aiur.Modules.prepare (TypedLower.linkedProgram goldF lpAdd) ["Prog::main0"] with
    | .error e, _ => s!"prepare_enum_error: {e}"
    | _, .error e => s!"prepare_add_error: {e}"
    | .ok prepEnum, .ok prepAdd =>
      let sEnum := prepEnum.environment.source
      let sAdd := prepAdd.environment.source
      let sDropEnum : Generic.Source goldF :=
        { sEnum with program := { sEnum.program with enums := [] } }
      let sTamperRet : Generic.Source goldF :=
        { sEnum with program := { sEnum.program with functions := sEnum.program.functions.map fun f =>
            if f.name == "Prog::f0" then { f with result := .field } else f } }
      if !checkTypedWorldFull sEnum lpEnum then "fail: checkTypedWorldFull enum"
      else if !checkTypedWorldFull sAdd lpAdd then "fail: checkTypedWorldFull byte256"
      else if !checkTypedWorld sDropEnum lpEnum then "fail: drop enum expected legacy true"
      else if checkTypedWorldFull sDropEnum lpEnum then "fail: drop enum passed full"
      else if !checkTypedWorld sTamperRet lpEnum then "fail: tamper ret expected legacy true"
      else if checkTypedWorldFull sTamperRet lpEnum then "fail: tamper ret passed full"
      else "ok"

def suite : LSpec.Spec := LSpec.describe "TypedWorld" do
  LSpec.itCheck "guard_001" (fun () =>
    smokeCheckU64Pinning == "ok"
  )
  LSpec.itCheck "guard_002: Compile-Time Real-Library Positive & Negative Controls (`S6-04`)" (fun () =>
    smokeCheckU32U64Typed == "ok"
  )
  LSpec.itCheck "guard_003: Tier `.byte256` with `natAdd`" (fun () =>
    smokeCheckTypedWorldFull == "ok"
  )

end TypedWorldSection

namespace ScalarGuardSection
open IxCC.Fir (Var FunId Program Code Arg Rhs)
open IxCC.Key (CtorKey)
open IxCC.AiurBackend.ScalarGuard

private def demo (k : Code) : Code :=
  .bind 2 (.prim .natMod [.var 0, .lit (.nat 4294967296)]) k

def suite : LSpec.Spec := LSpec.describe "ScalarGuard" do
  LSpec.itCheck "guard_001" (fun () =>
         check 910 (.src 9351) 4 .clear
    (.bind 1 (.prim .natBlt [.var 0, .lit (.nat 55296)])
      (.case 1 [.mk (.src 9351) (demo (.tcall 910 [.var 2, .var 3]))] none))
  )
  LSpec.itCheck "guard_002" (fun () =>
    !(check 910 (.src 9351) 2 .clear (demo (.tcall 910 [.var 2, .var 3])))
  )
  LSpec.itCheck "guard_003" (fun () =>
         !(check 910 (.src 9351) 5 .clear
    (.bind 1 (.prim .natBlt [.var 0, .lit (.nat 55296)])
      (.case 1 [.mk (.src 9351) (.bind 0 (.arg (.var 3))
        (demo (.tcall 910 [.var 2, .var 3])))] none)))
  )

end ScalarGuardSection

def suite : LSpec.Spec := LSpec.describe "CompilerPasses" do
  AggrPairEntrySection.suite
  DeadFieldEraseSection.suite
  InlineFuseCheckSection.suite
  GuessLowerSection.suite
  PeepholeSection.suite
  WorldSection.suite
  FuelEraseSection.suite
  TypedRepSection.suite
  ConstFoldProofSection.suite
  SplitFastpathSection.suite
  PolyFunSpecializeSection.suite
  InlineFuseSection.suite
  TypedWorldSection.suite
  ScalarGuardSection.suite

end IxCCAiurTests.CompilerPassTests
