import LSpec
import IxCCAiur.WitnessIO
import IxCCAiur.BigNatLower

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

def suite : LSpec.Spec := LSpec.describe "LowerAndIntrinsics" do
  WitnessIOSection.suite
  BigNatLowerSection.suite

end IxCCAiurTests.LowerAndIntrinsicsTests
