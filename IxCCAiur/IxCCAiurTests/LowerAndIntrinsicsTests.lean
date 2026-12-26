import LSpec
import Batteries.Tactic.OpenPrivate
import IxCCAiur.WitnessIO
import IxCCAiur.BigNatLower
import IxCCAiur.U32WorldSpecConstructive
import IxCCAiur.CompressionIntrinsics
import IxCCAiur.CompressionIntrinsicsStarkWireProof
import IxCCAiur.NativeGlBytesProof
import IxCCAiur.KernelPrimSpec
import IxCCAiur.Blake2bSpec
import IxCCAiur.BytesPrimSpec
import IxCCAiur.CodecPrimSpec
import IxCCAiur.ContainerPrimSpec
import IxCCAiur.BytesPrimLink
import IxCCAiur.CodecPrimLink
import IxCCAiur.ContainerPrimLink
import IxCCAiur.BoundAdapters
import IxCCAiur.BigNatGlAddProof

/-! # Compiled LSpec Suite for `WitnessIO` and `BigNatLower`

Migrated verbatim from inline `#guard` assertions in `WitnessIO.lean` and `BigNatLower.lean`. -/

set_option autoImplicit false
set_option compiler.extract_closed false

namespace IxCCAiurTests.LowerAndIntrinsicsTests

namespace WitnessIOSection
open IxCC.AiurBackend.WitnessIO

def suite : LSpec.Spec := LSpec.describe "WitnessIO" do
  LSpec.itCheck "guard_001: Assert rec = tag and return tag" (fun () =>
    smokeCheckIxvmIOElab == "ok"
  )

end WitnessIOSection

namespace BigNatLowerSection
open IxCC.Fir (Program Fun FunId Var JoinId Arg Rhs Code Alt CtorInfo)
open IxCC.Key
open IxCC.Lam (Lit Prim)
open IxCC.Shape (Shape)
open IxCC.Fir.Shape (ShapeCert FunShapes)
open IxCC.AiurBackend.Lower
  (Ty Expr Pat Fn natLimit objName objTy funName entryName jpFunName localName
   entryParamName ctorNameOf allDistinct objCtorNames mk natE erasedE strE pN pC
   callE vE litE letE seqE matchE addE subE assertion)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.TypedRep
open IxCC.AiurBackend.TypedLower
  (TCx Demand TState TLowerM TVarMap OffMap LoadedMap lookupLoaded codeProjectsVar
   LoweredProgram mulE dataToObjFnName objToDataFnName u32LitExpr u64LitExpr
   skipObjNatArm demandedHelpers)
open IxCC.AiurBackend
open IxCC.AiurBackend.BigNatLower

/-! ## 6. Unit Tests (`#guard`) for `S4-02` & `S4-06` -/


private def mkTestVars (vs : List (Var × Shape)) : IxCC.Src.NatMap Shape :=
  vs.foldl (fun m (x, s) => m.insert x s) .leaf

private def testKnownNat : IxCC.Lam.Known :=
  { natZero := some (.src 0), natSucc := some (.src 1) }

private def testNatCtors : List IxCC.Lam.CtorInfo :=
  [{ key := .src 0, tag := 0, arity := 0 },
   { key := .src 1, tag := 1, arity := 1 }]

/-- Test 1: Acyclic `f(x) = x * x` (`natMul`). -/
private def testSqProg : Program :=
  let fd : Fun := {
    key := .const 0 []
    params := [(0, .tobj)]
    body := .bind 1 (.prim .natMul [.var 0, .var 0]) (.ret (.var 1))
    vars := 2
  }
  { funs := IxCC.Src.NatMap.leaf.insert 0 fd
    size := 1
    exports := [0]
    ctors := testNatCtors
    known := testKnownNat }

private def testSqCert : ShapeCert :=
  let fsh : FunShapes := { params := [.nat], ret := .nat, vars := mkTestVars [(0, .nat), (1, .nat)] }
  { funs := IxCC.Src.NatMap.leaf.insert 0 fsh }

-- Empty plan MUST fail `overflowFree` and `TypedLower.typedOverflowFree` on `x * x`!

/-- Test 2: Cyclic `fib(n)` (`natAdd`). -/
private def testFibProg : Program :=
  let body : Code :=
    .case 0
      [.mk (.src 0) (.ret (.lit (.nat 0))),
       .mk (.src 1)
         (.bind 1 (.proj 0 (.src 1) 0) <|
          .case 1
            [.mk (.src 0) (.ret (.lit (.nat 1))),
             .mk (.src 1)
               (.bind 2 (.proj 1 (.src 1) 0) <|
                .bind 3 (.call 0 [.var 1]) <|
                .bind 4 (.call 0 [.var 2]) <|
                .bind 5 (.prim .natAdd [.var 3, .var 4]) <|
                .ret (.var 5))]
            none)]
      none
  let fd : Fun := {
    key := .const 1 []
    params := [(0, .tobj)]
    body := body
    vars := 6
  }
  { funs := IxCC.Src.NatMap.leaf.insert 0 fd
    size := 1
    exports := [0]
    ctors := testNatCtors
    known := testKnownNat }

private def testFibCert : ShapeCert :=
  let fsh : FunShapes :=
    { params := [.nat], ret := .nat
      vars := mkTestVars [(0, .nat), (1, .nat), (2, .nat), (3, .nat), (4, .nat), (5, .nat)] }
  { funs := IxCC.Src.NatMap.leaf.insert 0 fsh }


/-- Test 3: `tEntryBigLimbE` lowers `f(x : .bigNat) = x` with `Lists::List<UInt64::U64>`
input and NO `check_u56`, and preserves `exportIsBigNat = [true]`. -/
private def testIdBigProg : Program :=
  let fd : Fun := {
    key := .const 2 []
    params := [(0, .tobj)]
    body := .ret (.var 0)
    vars := 1
  }
  { funs := IxCC.Src.NatMap.leaf.insert 0 fd
    size := 1
    exports := [0]
    ctors := testNatCtors
    known := testKnownNat }

private def testIdBigCert : ShapeCert :=
  let fsh : FunShapes := { params := [.nat], ret := .nat, vars := mkTestVars [(0, .nat)] }
  { funs := IxCC.Src.NatMap.leaf.insert 0 fsh }

private def testIdBigAllPlan : BigNatPlan := inferBigNatPlanAll testIdBigProg testIdBigCert

private def testIdLimbEntryOk : Bool :=
  let feat := scanFeatures testIdBigProg
  let fast := buildFastRepEnv testIdBigProg testIdBigCert feat
  let cx : BigCx := {
    base := { P := testIdBigProg, cert := testIdBigCert, feat, sched := {} }
    bigPlan := testIdBigAllPlan
    fast
  }
  match (tEntryBigLimbE cx 0 0).run {} with
  | .ok ((entryFn, retR), st) =>
    entryFn.params == [(entryParamName 0, limbsTy)] &&
    entryFn.result == limbsTy &&
    entryFn.body == callE (funName 0) [vE (entryParamName 0)] &&
    retR == .bigNat &&
    !st.base.demand.needCheckU56
  | .error _ => false


private def testIdLimbLowerOk : Bool :=
  match lowerProgramWithBigNatLimbEntry testIdBigProg testIdBigCert {} (some testIdBigAllPlan) with
  | .ok (lp, _) => lp.exportIsBigNat == [true] && !lp.demand.needCheckU56
  | .error _ => false


/-- Narrowing coercion plan (`.bigNat` param returned as `.base (.nat _)`) is rejected. -/
private def testBadNarrowPlan : BigNatPlan :=
  { bigVars := ({} : Std.HashSet (FunId × Var)).insert (0, 0) }


/-- Test 4: `.w32` and `.w64` `case` lower cleanly without error in both `TypedLower`
and `BigNatLower`. -/
private def testWordCaseProg : Program :=
  let fd : Fun := {
    key := .const 3 []
    params := [(0, .tobj)]
    body := .case 0
      [.mk (.src 0) (.ret (.lit (.nat 0))),
       .mk (.src 1) (.ret (.lit (.nat 1)))]
      none
    vars := 1
  }
  { funs := IxCC.Src.NatMap.leaf.insert 0 fd
    size := 1
    exports := [0]
    ctors := testNatCtors
    known := testKnownNat }

private def testWordCaseCert (w : IxCC.Src.Width) : ShapeCert :=
  let fsh : FunShapes := { params := [.word w], ret := .nat, vars := mkTestVars [(0, .word w)] }
  { funs := IxCC.Src.NatMap.leaf.insert 0 fsh }


/-- Test 5: `.word .w64 .toNat` is upgraded by `inferBigNatPlanSound`, passes `overflowFree`,
and fails `TypedLower.typedOverflowFree` / empty-plan `overflowFree`. -/
private def testW64ToNatProg : Program :=
  let fd : Fun := {
    key := .const 4 []
    params := [(0, .tobj)]
    body := .bind 1 (.prim (.word .w64 .toNat) [.var 0]) (.ret (.var 1))
    vars := 2
  }
  { funs := IxCC.Src.NatMap.leaf.insert 0 fd
    size := 1
    exports := [0]
    ctors := testNatCtors
    known := testKnownNat }

private def testW64ToNatCert : ShapeCert :=
  let fsh : FunShapes :=
    { params := [.word .w64], ret := .nat, vars := mkTestVars [(0, .word .w64), (1, .nat)] }
  { funs := IxCC.Src.NatMap.leaf.insert 0 fsh }


/-- Test 6: `typedInhabitedDataOk` accepts inhabited data and rejects all-self-recursive data. -/
private def testLoopDataCert : ShapeCert :=
  { datas := [{ ind := 10, params := [], ctors := [(.src 1, [.data 0])], struct := false }] }

private def testListDataCert : ShapeCert :=
  { datas := [{ ind := 11, params := [], ctors := [(.src 0, []), (.src 1, [.data 0])], struct := false }] }


/-- Test 7: `typedNoArrPrims` rejects programs containing `Prim.arr` and accepts scalar programs. -/
private def testArrPrimProg : Program :=
  let fd : Fun := {
    key := .const 5 []
    params := [(0, .tobj)]
    body := .bind 1 (.prim (.arr .size) [.var 0]) (.ret (.var 1))
    vars := 2
  }
  { funs := IxCC.Src.NatMap.leaf.insert 0 fd
    size := 1
    exports := [0]
    ctors := testNatCtors
    known := testKnownNat }


/-- Test 8: Safe modular `.word .w32 .ofNat` on a `.bigNat` intermediate passes both
`overflowFree` and `noNarrowingCoerceBig`. -/
private def testModU32Prog : Program :=
  let fd : Fun := {
    key := .const 6 []
    params := [(0, .tobj)]
    body :=
      .bind 1 (.prim .natMul [.var 0, .var 0]) <|
      .bind 2 (.prim (.word .w32 .ofNat) [.var 1]) <|
      .ret (.var 2)
    vars := 3
  }
  { funs := IxCC.Src.NatMap.leaf.insert 0 fd
    size := 1
    exports := [0]
    ctors := testNatCtors
    known := testKnownNat }

private def testModU32Cert : ShapeCert :=
  let fsh : FunShapes :=
    { params := [.nat], ret := .word .w32
      vars := mkTestVars [(0, .nat), (1, .nat), (2, .word .w32)] }
  { funs := IxCC.Src.NatMap.leaf.insert 0 fsh }


/-- Test 9: Statically bounded `natLt 1000` multiplication needs NO `BigNat` upgrade and passes
both `TypedLower.typedOverflowFree` and empty-plan `forwardLowerable`. -/
private def testBoundedSqCert : ShapeCert :=
  let fsh : FunShapes :=
    { params := [.natLt 1000], ret := .natLt 1000000
      vars := mkTestVars [(0, .natLt 1000), (1, .natLt 1000000)] }
  { funs := IxCC.Src.NatMap.leaf.insert 0 fsh }


/-- Test 10: Mixed-parameter `tEntryBigLimbE` accepts validated `Field` for bounded `.base (.nat _)`
and `Lists::List<UInt64::U64>` directly for `.bigNat`. -/
private def testMixedProg : Program :=
  let fd : Fun := {
    key := .const 7 []
    params := [(0, .tobj), (1, .tobj)]
    body := .ret (.var 1)
    vars := 2
  }
  { funs := IxCC.Src.NatMap.leaf.insert 0 fd
    size := 1
    exports := [0]
    ctors := testNatCtors
    known := testKnownNat }

private def testMixedCert : ShapeCert :=
  let fsh : FunShapes :=
    { params := [.natLt 100, .nat], ret := .nat
      vars := mkTestVars [(0, .natLt 100), (1, .nat)] }
  { funs := IxCC.Src.NatMap.leaf.insert 0 fsh }

private def testMixedLimbOk : Bool :=
  let plan := inferBigNatPlanAll testMixedProg testMixedCert
  let feat := scanFeatures testMixedProg
  let fast := buildFastRepEnv testMixedProg testMixedCert feat
  let cx : BigCx := {
    base := { P := testMixedProg, cert := testMixedCert, feat, sched := {} }
    bigPlan := plan
    fast
  }
  match (tEntryBigLimbE cx 0 0).run {} with
  | .ok ((entryFn, retR), st) =>
    entryFn.params == [(entryParamName 0, (.field : Ty)), (entryParamName 1, limbsTy)] &&
    entryFn.result == limbsTy &&
    retR == .bigNat &&
    st.base.demand.needCheckU56
  | .error _ => false


/-- Test 11 (Wave 16 Bug 4 regression): `VerifyParams`-owned bounded `< 2^56` data fields
(`ByteList` head byte, `DigestWords` words, `tagsPair` tag) MUST stay 1-column `Field` even when
wide arithmetic (`natShl`) flows into their constructors, while unrelated `List Nat` types still
promote to `BigNat` (`Lists::List<UInt64::U64>`). -/
private def testParamsByteCtors : List IxCC.Lam.CtorInfo :=
  testNatCtors ++
  [ { key := .src 10, tag := 0, arity := 0 }
  , { key := .src 11, tag := 1, arity := 2 }
  , { key := .src 12, tag := 0, arity := 8 }
  , { key := .src 13, tag := 0, arity := 2 }
  , { key := .src 14, tag := 0, arity := 0 }
  , { key := .src 15, tag := 1, arity := 2 }
  , { key := .src 16, tag := 0, arity := 2 }
  , { key := .src 17, tag := 0, arity := 0 }
  , { key := .src 18, tag := 1, arity := 2 }
  , { key := .src 19, tag := 0, arity := 7 }
  , { key := .src 20, tag := 0, arity := 0 }
  , { key := .src 21, tag := 1, arity := 2 } ]

private def testParamsByteProg : Program :=
  let fd : Fun := {
    key := .const 8 []
    params := [(0, .tobj)]
    body :=
      .bind 1 (.prim .natShl [.var 0, .lit (.nat 4)]) <|
      .bind 2 (.ctor { key := .src 10, tag := 0, nobj := 0, fieldKinds := [] } []) <|
      .bind 3 (.ctor { key := .src 11, tag := 1, nobj := 2, fieldKinds := [.shared, .shared] } [.var 1, .var 2]) <|
      .bind 4 (.ctor { key := .src 20, tag := 0, nobj := 0, fieldKinds := [] } []) <|
      .bind 5 (.ctor { key := .src 21, tag := 1, nobj := 2, fieldKinds := [.shared, .shared] } [.var 1, .var 4]) <|
      .ret (.var 0)
    vars := 6
  }
  { funs := IxCC.Src.NatMap.leaf.insert 0 fd
    size := 1
    exports := [0]
    ctors := testParamsByteCtors
    known := testKnownNat }

private def testParamsByteCert : ShapeCert :=
  let fsh : FunShapes := {
    params := [.nat]
    ret := .nat
    vars := mkTestVars
      [(0, .nat), (1, .nat), (2, .data 0), (3, .data 0), (4, .data 7), (5, .data 7)]
  }
  { funs := IxCC.Src.NatMap.leaf.insert 0 fsh
    datas :=
      [ { ind := 100, params := [], struct := false, ctors := [(.src 10, []), (.src 11, [.nat, .data 0])] }
      , { ind := 101, params := [], struct := true,  ctors := [(.src 12, List.replicate 8 .nat)] }
      , { ind := 102, params := [], struct := true,  ctors := [(.src 13, [.data 1, .data 0])] }
      , { ind := 103, params := [], struct := false, ctors := [(.src 14, []), (.src 15, [.data 2, .data 3])] }
      , { ind := 104, params := [], struct := true,  ctors := [(.src 16, [.data 1, .nat])] }
      , { ind := 105, params := [], struct := false, ctors := [(.src 17, []), (.src 18, [.data 4, .data 5])] }
      , { ind := 106, params := [], struct := true,  ctors := [(.src 19, [.data 0, .data 3, .data 3, .data 3, .data 3, .data 5, .data 3])] }
      , { ind := 107, params := [], struct := false, ctors := [(.src 20, []), (.src 21, [.nat, .data 7])] } ] }

private def testParamsByteProtectedOk : Bool :=
  let plan := inferBigNatPlan testParamsByteProg testParamsByteCert (scanFeatures testParamsByteProg)
  let bytesClean := !plan.isBigDataField 0 1 0
  let otherPromoted := plan.isBigDataField 7 1 0
  let lowerOk := match lowerProgramWithBigNat testParamsByteProg testParamsByteCert with
    | .ok (lp, _) =>
      let d0Ok := match lp.program.enums.find? (·.name == "D0") with
        | some ed => ed.constructors.any fun c => c.fields == [.field, .ptr (.named "D0" [])]
        | none => false
      let d7Ok := match lp.program.enums.find? (·.name == "D7") with
        | some ed => ed.constructors.any fun c => c.fields == [limbsTy, .ptr (.named "D7" [])]
        | none => false
      d0Ok && d7Ok
    | .error _ => false
  bytesClean && otherPromoted && lowerOk

def suite : LSpec.Spec := LSpec.describe "BigNatLower" do
  LSpec.itCheck "guard_001: 6. Unit Tests (`#guard`) for `S4-02` & `S4-06`" (fun () =>
    (inferBigNatPlanSound testSqProg testSqCert).isBigVar 0 1 == true
  )
  LSpec.itCheck "guard_002: 6. Unit Tests (`#guard`) for `S4-02` & `S4-06`" (fun () =>
    (inferBigNatPlanSound testSqProg testSqCert).isBigRet 0 == true
  )
  LSpec.itCheck "guard_003: 6. Unit Tests (`#guard`) for `S4-02` & `S4-06`" (fun () =>
    overflowFree testSqProg testSqCert (inferBigNatPlanSound testSqProg testSqCert) == true
  )
  LSpec.itCheck "guard_004: 6. Unit Tests (`#guard`) for `S4-02` & `S4-06`" (fun () =>
    noNarrowingCoerceBig testSqProg testSqCert (inferBigNatPlanSound testSqProg testSqCert) == true
  )
  LSpec.itCheck "guard_005: 6. Unit Tests (`#guard`) for `S4-02` & `S4-06`" (fun () =>
    forwardLowerable testSqProg testSqCert (inferBigNatPlanSound testSqProg testSqCert) == true
  )
  LSpec.itCheck "guard_006: 6. Unit Tests (`#guard`) for `S4-02` & `S4-06`" (fun () =>
    (inferBigNatPlanAll testSqProg testSqCert).isBigVar 0 0 == true
  )
  LSpec.itCheck "guard_007: 6. Unit Tests (`#guard`) for `S4-02` & `S4-06`" (fun () =>
    (inferBigNatPlanAll testSqProg testSqCert).isBigVar 0 1 == true
  )
  LSpec.itCheck "guard_008: 6. Unit Tests (`#guard`) for `S4-02` & `S4-06`" (fun () =>
    (inferBigNatPlanAll testSqProg testSqCert).isBigRet 0 == true
  )
  LSpec.itCheck "guard_009: 6. Unit Tests (`#guard`) for `S4-02` & `S4-06`" (fun () =>
    overflowFree testSqProg testSqCert (inferBigNatPlanAll testSqProg testSqCert) == true
  )
  LSpec.itCheck "guard_010: 6. Unit Tests (`#guard`) for `S4-02` & `S4-06`" (fun () =>
    forwardLowerable testSqProg testSqCert (inferBigNatPlanAll testSqProg testSqCert) == true
  )
  LSpec.itCheck "guard_011: Empty plan MUST fail `overflowFree` and `TypedLower.typedOverflowFree` o" (fun () =>
    overflowFree testSqProg testSqCert .empty == false
  )
  LSpec.itCheck "guard_012: Empty plan MUST fail `overflowFree` and `TypedLower.typedOverflowFree` o" (fun () =>
    TypedLower.typedOverflowFree testSqProg testSqCert == false
  )
  LSpec.itCheck "guard_013: Empty plan MUST fail `overflowFree` and `TypedLower.typedOverflowFree` o" (fun () =>
    (inferBigNatPlanSound testFibProg testFibCert).isBigVar 0 5 == true
  )
  LSpec.itCheck "guard_014: Empty plan MUST fail `overflowFree` and `TypedLower.typedOverflowFree` o" (fun () =>
    (inferBigNatPlanSound testFibProg testFibCert).isBigRet 0 == true
  )
  LSpec.itCheck "guard_015: Empty plan MUST fail `overflowFree` and `TypedLower.typedOverflowFree` o" (fun () =>
    overflowFree testFibProg testFibCert (inferBigNatPlanSound testFibProg testFibCert) == true
  )
  LSpec.itCheck "guard_016: Empty plan MUST fail `overflowFree` and `TypedLower.typedOverflowFree` o" (fun () =>
    noNarrowingCoerceBig testFibProg testFibCert (inferBigNatPlanSound testFibProg testFibCert) == true
  )
  LSpec.itCheck "guard_017: Empty plan MUST fail `overflowFree` and `TypedLower.typedOverflowFree` o" (fun () =>
    forwardLowerable testFibProg testFibCert (inferBigNatPlanSound testFibProg testFibCert) == true
  )
  LSpec.itCheck "guard_018: Empty plan MUST fail `overflowFree` and `TypedLower.typedOverflowFree` o" (fun () =>
    overflowFree testFibProg testFibCert (inferBigNatPlanAll testFibProg testFibCert) == true
  )
  LSpec.itCheck "guard_019: Empty plan MUST fail `overflowFree` and `TypedLower.typedOverflowFree` o" (fun () =>
    forwardLowerable testFibProg testFibCert (inferBigNatPlanAll testFibProg testFibCert) == true
  )
  LSpec.itCheck "guard_020: Empty plan MUST fail `overflowFree` and `TypedLower.typedOverflowFree` o" (fun () =>
    overflowFree testFibProg testFibCert .empty == false
  )
  LSpec.itCheck "guard_021: Empty plan MUST fail `overflowFree` and `TypedLower.typedOverflowFree` o" (fun () =>
    testIdLimbEntryOk == true
  )
  LSpec.itCheck "guard_022: Empty plan MUST fail `overflowFree` and `TypedLower.typedOverflowFree` o" (fun () =>
    testIdLimbLowerOk == true
  )
  LSpec.itCheck "guard_023: Empty plan MUST fail `overflowFree` and `TypedLower.typedOverflowFree` o" (fun () =>
    noNarrowingCoerceBig testIdBigProg testIdBigCert testBadNarrowPlan == false
  )
  LSpec.itCheck "guard_024: Empty plan MUST fail `overflowFree` and `TypedLower.typedOverflowFree` o" (fun () =>
    forwardLowerable testIdBigProg testIdBigCert testBadNarrowPlan == false
  )
  LSpec.itCheck "guard_025: Empty plan MUST fail `overflowFree` and `TypedLower.typedOverflowFree` o" (fun () =>
    (TypedLower.lowerProgram testWordCaseProg (testWordCaseCert .w32)).isOk == true
  )
  LSpec.itCheck "guard_026: Empty plan MUST fail `overflowFree` and `TypedLower.typedOverflowFree` o" (fun () =>
    (TypedLower.lowerProgram testWordCaseProg (testWordCaseCert .w64)).isOk == true
  )
  LSpec.itCheck "guard_027: Empty plan MUST fail `overflowFree` and `TypedLower.typedOverflowFree` o" (fun () =>
    (lowerProgramWithBigNatLimbEntry testWordCaseProg (testWordCaseCert .w32)).isOk == true
  )
  LSpec.itCheck "guard_028: Empty plan MUST fail `overflowFree` and `TypedLower.typedOverflowFree` o" (fun () =>
    (lowerProgramWithBigNatLimbEntry testWordCaseProg (testWordCaseCert .w64)).isOk == true
  )
  LSpec.itCheck "guard_029: Empty plan MUST fail `overflowFree` and `TypedLower.typedOverflowFree` o" (fun () =>
    (inferBigNatPlanSound testW64ToNatProg testW64ToNatCert).isBigVar 0 1 == true
  )
  LSpec.itCheck "guard_030: Empty plan MUST fail `overflowFree` and `TypedLower.typedOverflowFree` o" (fun () =>
    (inferBigNatPlanSound testW64ToNatProg testW64ToNatCert).isBigRet 0 == true
  )
  LSpec.itCheck "guard_031: Empty plan MUST fail `overflowFree` and `TypedLower.typedOverflowFree` o" (fun () =>
    overflowFree testW64ToNatProg testW64ToNatCert (inferBigNatPlanSound testW64ToNatProg testW64ToNatCert) == true
  )
  LSpec.itCheck "guard_032: Empty plan MUST fail `overflowFree` and `TypedLower.typedOverflowFree` o" (fun () =>
    noNarrowingCoerceBig testW64ToNatProg testW64ToNatCert (inferBigNatPlanSound testW64ToNatProg testW64ToNatCert) == true
  )
  LSpec.itCheck "guard_033: Empty plan MUST fail `overflowFree` and `TypedLower.typedOverflowFree` o" (fun () =>
    forwardLowerable testW64ToNatProg testW64ToNatCert (inferBigNatPlanSound testW64ToNatProg testW64ToNatCert) == true
  )
  LSpec.itCheck "guard_034: Empty plan MUST fail `overflowFree` and `TypedLower.typedOverflowFree` o" (fun () =>
    overflowFree testW64ToNatProg testW64ToNatCert .empty == false
  )
  LSpec.itCheck "guard_035: Empty plan MUST fail `overflowFree` and `TypedLower.typedOverflowFree` o" (fun () =>
    TypedLower.typedOverflowFree testW64ToNatProg testW64ToNatCert == false
  )
  LSpec.itCheck "guard_036: Empty plan MUST fail `overflowFree` and `TypedLower.typedOverflowFree` o" (fun () =>
    TypedLower.typedInhabitedDataOk testIdBigProg testLoopDataCert == false
  )
  LSpec.itCheck "guard_037: Empty plan MUST fail `overflowFree` and `TypedLower.typedOverflowFree` o" (fun () =>
    TypedLower.typedInhabitedDataOk testIdBigProg testListDataCert == true
  )
  LSpec.itCheck "guard_038: Empty plan MUST fail `overflowFree` and `TypedLower.typedOverflowFree` o" (fun () =>
    TypedLower.typedNoArrPrims testArrPrimProg == false
  )
  LSpec.itCheck "guard_039: Empty plan MUST fail `overflowFree` and `TypedLower.typedOverflowFree` o" (fun () =>
    TypedLower.typedNoArrPrims testSqProg == true
  )
  LSpec.itCheck "guard_040: Empty plan MUST fail `overflowFree` and `TypedLower.typedOverflowFree` o" (fun () =>
    forwardLowerable testArrPrimProg testSqCert (inferBigNatPlanAll testArrPrimProg testSqCert) == false
  )
  LSpec.itCheck "guard_041: Empty plan MUST fail `overflowFree` and `TypedLower.typedOverflowFree` o" (fun () =>
    (inferBigNatPlanSound testModU32Prog testModU32Cert).isBigVar 0 1 == true
  )
  LSpec.itCheck "guard_042: Empty plan MUST fail `overflowFree` and `TypedLower.typedOverflowFree` o" (fun () =>
    overflowFree testModU32Prog testModU32Cert (inferBigNatPlanSound testModU32Prog testModU32Cert) == true
  )
  LSpec.itCheck "guard_043: Empty plan MUST fail `overflowFree` and `TypedLower.typedOverflowFree` o" (fun () =>
    noNarrowingCoerceBig testModU32Prog testModU32Cert (inferBigNatPlanSound testModU32Prog testModU32Cert) == true
  )
  LSpec.itCheck "guard_044: Empty plan MUST fail `overflowFree` and `TypedLower.typedOverflowFree` o" (fun () =>
    forwardLowerable testModU32Prog testModU32Cert (inferBigNatPlanSound testModU32Prog testModU32Cert) == true
  )
  LSpec.itCheck "guard_045: Empty plan MUST fail `overflowFree` and `TypedLower.typedOverflowFree` o" (fun () =>
    (inferBigNatPlanSound testSqProg testBoundedSqCert).isEmpty == true
  )
  LSpec.itCheck "guard_046: Empty plan MUST fail `overflowFree` and `TypedLower.typedOverflowFree` o" (fun () =>
    TypedLower.typedOverflowFree testSqProg testBoundedSqCert == true
  )
  LSpec.itCheck "guard_047: Empty plan MUST fail `overflowFree` and `TypedLower.typedOverflowFree` o" (fun () =>
    forwardLowerable testSqProg testBoundedSqCert .empty == true
  )
  LSpec.itCheck "guard_048: Empty plan MUST fail `overflowFree` and `TypedLower.typedOverflowFree` o" (fun () =>
    testMixedLimbOk == true
  )
  LSpec.itCheck "guard_049: Empty plan MUST fail `overflowFree` and `TypedLower.typedOverflowFree` o" (fun () =>
    testParamsByteProtectedOk == true
  )

end BigNatLowerSection

namespace MigratedSmokeAndGuardSection

open IxCC.AiurBackend
open IxCC.AiurBackend.Lower (Expr Pat Fn vE litE letE matchE callE)
open private strObjSourceLayout from IxCCAiur.PrimLinkDefs
open private blake3DigestTy from IxCCAiur.CompressionIntrinsicsDefs
open private negCtrlSpecA negCtrlSpecB negCtrlFixpointRejected from IxCCAiur.ContainerPrimLink
open private smokeCheckU32SpecPrepare from IxCCAiur.U32WorldSpecConstructive

private def checkNativeGlBytesPrepareOk : Bool :=
  let entryMod : Aiur.Modules.Program Nat :=
    { modules := [{
        name := "NativeGlSmoke"
        body := .definitions { program := {
          functions := [{
            name := "entry"
            params := [("v", .field)]
            result := .field
            isInline := false
            body :=
              letE "bs" (callE "Goldilocks::gl_to_bytes" [vE "v"]) <|
              letE "u" (callE "UInt64::from_bytes" [vE "bs"]) <|
              letE "bs2" (callE "UInt64::to_bytes" [vE "u"]) <|
              callE "Goldilocks::gl_from_bytes" [vE "bs2"]
          }]
        }}
      }] }
  let prog : Aiur.Modules.Program Aiur.Library.U32.Goldilocks.F :=
    (((Aiur.Library.U64.source.append Aiur.Library.Field.declarations).append
        Aiur.Library.Field.Goldilocks.declarations).append entryMod).toField _
  match Aiur.Modules.prepare prog ["NativeGlSmoke::entry"] with
  | .error _ => false
  | .ok prep => NativeGlBytes.checkNativeGlBytes prep.environment.source

private def testHintEnums : List Aiur.Generic.EnumDecl :=
  [ { name := "D5", constructors :=
        [{ name := "Nil", fields := [] }, { name := "Cons", fields := [.field, .ptr (.named "D5" [])] }] }
  , { name := "Wrap", constructors := [{ name := "mk", fields := [.named "D5" []] }] }
  , { name := "Outer", constructors := [{ name := "mk", fields := [.tuple [.field, .named "Wrap" []]] }] }
  , { name := "Loop", constructors := [{ name := "mk", fields := [.named "Loop" []] }] }
  , { name := "FlatDW", constructors := [{ name := "mk", fields := List.replicate 8 .field }] } ]

private def testHintDesc : WitnessIO.DataByteListDesc :=
  { enumName := "D5", nilCtor := "Nil", consCtor := "Cons" }

private def kernelPrimLinkRegressionOk : Bool :=
  let boolTy : Lower.Ty := .named "E_bool" []
  let dInt : Lower.Ty := .named "D183" []
  let ptrDInt : Lower.Ty := .ptr dInt
  let enumsNoBN : List Aiur.Generic.EnumDecl :=
    [ { name := "E_bool", constructors := [{ name := "C0", fields := [] }, { name := "C1", fields := [] }] }
    , { name := "D183", constructors := [{ name := "C2", fields := [boolTy, Lower.objTy] }] }
    , { name := "Obj", constructors := [{ name := "N", fields := [.field] }] } ]
  let enumsBN : List Aiur.Generic.EnumDecl :=
    [ { name := "E_bool", constructors := [{ name := "C0", fields := [] }, { name := "C1", fields := [] }] }
    , { name := "D183", constructors := [{ name := "C2", fields := [boolTy, Lower.objTy] }] }
    , { name := "D184", constructors := [{ name := "C2", fields := [boolTy, KernelPrimSpec.limbsTy] }] }
    , { name := "Obj", constructors := [{ name := "N", fields := [.field] }, { name := "BN", fields := [KernelPrimSpec.limbsTy] }] } ]
  let okUnboxed := (KernelPrimLink.kernelPrimOpBody .intNeg [("a", dInt)] dInt enumsNoBN).isSome
  let okBoxedNoBN := (KernelPrimLink.kernelPrimOpBody .intNeg [("a", ptrDInt)] ptrDInt enumsNoBN).isSome
  let okBoxedBN := (KernelPrimLink.kernelPrimOpBody .intNeg [("a", ptrDInt)] ptrDInt enumsBN).isSome
  let okBoxedAdd := (KernelPrimLink.kernelPrimOpBody .intAdd [("a", ptrDInt), ("b", ptrDInt)] ptrDInt enumsBN).isSome
  let okBoxedAbs := (KernelPrimLink.kernelPrimOpBody .intNatAbs [("a", ptrDInt)] Lower.objTy enumsBN).isSome
  let okBoxedLimbs := (KernelPrimLink.kernelPrimOpBody .intNeg [("a", .ptr (.named "D184" []))] (.ptr (.named "D184" [])) enumsBN).isSome
  let okStrFallback :=
    strObjSourceLayout .strByteSize enumsBN [Lower.objTy] .field &&
    strObjSourceLayout .strLastChar enumsBN [Lower.objTy] .field &&
    strObjSourceLayout .strEq enumsBN [Lower.objTy, Lower.objTy] boolTy &&
    strObjSourceLayout .strAppend enumsBN [Lower.objTy, Lower.objTy] Lower.objTy &&
    strObjSourceLayout .strUtf8Encode enumsBN [.field, Lower.objTy] Lower.objTy &&
    !strObjSourceLayout .strByteSize enumsBN [WitnessIO.byteStreamTy] .field &&
    !strObjSourceLayout .intNeg enumsBN [Lower.objTy] Lower.objTy
  okUnboxed && okBoxedNoBN && okBoxedBN && okBoxedAdd && okBoxedAbs && okBoxedLimbs && okStrFallback

def suite : LSpec.Spec := LSpec.describe "MigratedSmokeAndGuards" do
  LSpec.itCheck "u32_world_spec_prepare" (fun () =>
    smokeCheckU32SpecPrepare == "ok")
  LSpec.itCheck "native_gl_bytes_check_positive" (fun () =>
    checkNativeGlBytesPrepareOk == true)
  LSpec.itCheck "compression_zero_copy_byte_list" (fun () =>
    CompressionIntrinsics.smokeCheckZeroCopyByteList == "ok")
  LSpec.itCheck "compression_stark_wire_intrinsics" (fun () =>
    CompressionIntrinsics.smokeCheckStarkWireIntrinsics == "ok")
  LSpec.itCheck "compression_stark_wire_native_gl_bytes" (fun () =>
    CompressionIntrinsicsStarkWireProof.smokeCheckNativeGlToBytesWorld == "ok")
  LSpec.itCheck "compression_dropFirstParam_guards" (fun () =>
    (CompressionIntrinsics.lowerCompressionCall
      [{ fnName := "addMod", op := .field .add, dropFirstParam := true, canInline := true }]
      true "addMod" (some []) [litE 97, vE "a", vE "b"] [litE 97, vE "a", vE "b"]
      (some FieldLower.goldilocksModulus) ==
      callE "addMod" [litE 97, vE "a", vE "b"]) &&
    (CompressionIntrinsics.lowerCompressionCall
      [{ fnName := "addMod", op := .field .add, dropFirstParam := true, canInline := true }]
      true "addMod" (some []) [litE FieldLower.goldilocksModulus, vE "a", vE "b"]
      [litE FieldLower.goldilocksModulus, vE "a", vE "b"]
      (some FieldLower.goldilocksModulus) ==
      FieldLower.fieldAddE (vE "a") (vE "b")) &&
    ((CompressionIntrinsics.lowerCompressionFn
      [{ fnName := "addMod", op := .field .add, dropFirstParam := true, canInline := true }]
      true
      { name := "addMod", params := [("m", .field), ("a", .field), ("b", .field)],
        result := .field, body := vE "m" }
      [] none false (some FieldLower.goldilocksModulus)).body == vE "m"))
  LSpec.itCheck "compression_blake3_hash_return_ty" (fun () =>
    (CompressionIntrinsics.compressionOpBody (.blake3 .hash) [("bs", WitnessIO.byteStreamTy)]
      WitnessIO.byteStreamTy [] none false == none) &&
    (CompressionIntrinsics.compressionOpBody (.blake3 .hash) [("bs", WitnessIO.byteStreamTy)]
      blake3DigestTy [] none false == some (callE "Blake3::hash" [vE "bs"])) &&
    (CompressionIntrinsics.compressionOpBody (.blake3 .hash) [("bs", WitnessIO.byteStreamTy)]
      WitnessIO.byteStreamTy [] none true ==
      some (callE "IxVMIO::address_to_stream"
        [callE "Blake3::digest_bytes" [callE "Blake3::hash" [vE "bs"]]])))
  LSpec.itCheck "compression_hint_safe_transitive" (fun () =>
    (CompressionIntrinsics.isHintSafeTyTransitive testHintEnums testHintDesc (.named "Wrap" []) == false) &&
    (CompressionIntrinsics.isHintSafeTyTransitive testHintEnums testHintDesc (.named "Outer" []) == false) &&
    (CompressionIntrinsics.isHintSafeTy testHintDesc (.named "Outer" []) testHintEnums == false) &&
    (CompressionIntrinsics.isHintSafeTyTransitive testHintEnums testHintDesc (.named "Loop" []) == false) &&
    (CompressionIntrinsics.isHintSafeTyTransitive testHintEnums testHintDesc (.named "FlatDW" []) == true) &&
    (CompressionIntrinsics.isHintSafeTy testHintDesc (.named "FlatDW" []) testHintEnums == true))
  LSpec.itCheck "kernel_prim_elab" (fun () =>
    KernelPrimSpec.smokeCheckKernelPrimElab == "ok")
  LSpec.itCheck "blake2b512_elab" (fun () =>
    Blake2bSpec.smokeCheckBlake2b512Elab == "ok")
  LSpec.itCheck "bytes_prim_elab" (fun () =>
    BytesPrimSpec.smokeCheckBytesPrimElab == "ok")
  LSpec.itCheck "codec_prim_elab" (fun () =>
    CodecPrimSpec.smokeCheckCodecPrimElab == "ok")
  LSpec.itCheck "container_prim_elab" (fun () =>
    ContainerPrimSpec.smokeCheckContainerPrimElab == "ok")
  LSpec.itCheck "kernel_prim_link_regression" (fun () =>
    kernelPrimLinkRegressionOk == true)
  LSpec.itCheck "bytes_prim_link_smoke" (fun () =>
    BytesPrimLink.smokeCheckBytesPrimLink == "ok")
  LSpec.itCheck "codec_prim_link_smoke" (fun () =>
    CodecPrimLink.smokeCheckCodecPrimLink == "ok")
  LSpec.itCheck "container_prim_link_smoke" (fun () =>
    ContainerPrimLink.smokeCheckContainerPrimLink == "ok")
  LSpec.itCheck "container_prim_opaque_neg_controls" (fun () =>
    (ContainerPrimLink.exprOpaqueSafe [negCtrlSpecA] (.load (vE "t")) == false) &&
    (ContainerPrimLink.exprOpaqueSafe [negCtrlSpecA]
      (matchE (.load (vE "t")) [(.wildcard, litE 0)]) == false) &&
    (ContainerPrimLink.exprOpaqueSafe [negCtrlSpecA]
      (matchE (.load (vE "t")) [(.bind "v", litE 0)]) == false) &&
    (ContainerPrimLink.exprOpaqueSafe [negCtrlSpecA]
      (letE "v" (.load (vE "t")) (matchE (vE "v") [(.wildcard, litE 0)])) == false) &&
    (ContainerPrimLink.exprOpaqueSafe [negCtrlSpecA]
      (.builtin .ptrEq [vE "t1", vE "t2"]) == false) &&
    (ContainerPrimLink.exprOpaqueSafe [negCtrlSpecA]
      (.builtin (.assertEq { message := some "eq" }) [.load (vE "t1"), .load (vE "t2")]) == false) &&
    (ContainerPrimLink.exprOpaqueSafe [negCtrlSpecA]
      (matchE (.load (vE "p"))
        [(.construct (.named "Box" []) "Mk" [.bind "x"], vE "x")]) == true) &&
    ((ContainerPrimLink.dedupTargetCoreEnums [negCtrlSpecA, negCtrlSpecB]).length == 1) &&
    (negCtrlFixpointRejected == true))
  LSpec.itCheck "bound_adapters_helpers_with_main0" (fun () =>
    BoundAdapters.smokeCheckBoundHelpersWithMain0 == "ok")
  LSpec.itCheck "bound_adapters_params_readers_world" (fun () =>
    ParamsEntry.checkParamsReadersWorld BoundAdapters.smokeParamsReadersSource BoundAdapters.smokeParamsDesc == true &&
    BoundLink.checkHelpersNoUserCalls BoundAdapters.smokeParamsReadersSource == true)
  LSpec.itCheck "bound_adapters_witness_io_tables" (fun () =>
    BoundAdapters.smokeCheckWitnessIOAndTableStructure == "ok")
  LSpec.itCheck "bignat_gl_add_layout_guards" (fun () =>
    (GoldilocksLimbMul.matchesAdd SelectedAddContract.sampleAddFun == true) &&
    (GoldilocksLimbMul.matchesAdd SelectedAddContract.sampleMulFun == false) &&
    ((BigNatGlAdd.layout? SelectedAddContract.sampleLoweredAddFn).isSome == true) &&
    ((BigNatGlAdd.layout? { SelectedAddContract.sampleLoweredAddFn with
        body := BigNatGlMul.boundBody "x" "y" "p" "r" }).isNone == true))

end MigratedSmokeAndGuardSection

def suite : LSpec.Spec := LSpec.describe "LowerAndIntrinsics" do
  WitnessIOSection.suite
  BigNatLowerSection.suite
  MigratedSmokeAndGuardSection.suite

end IxCCAiurTests.LowerAndIntrinsicsTests
