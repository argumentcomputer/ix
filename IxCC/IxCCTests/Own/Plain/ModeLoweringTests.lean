import IxCC.Own.Kind
import IxCC.Own.Plain.Check
import IxCC.Own.ModeLower
import IxCC.Own.Proof.ModeLower
import IxCC.Own.Plain.ModeElide
import IxCC.Own.Plain.Proof.ModeElide
import IxCC.Own.SplitUnique
import IxCC.Own.Proof.SplitUnique
import IxCCTests.GuardRunner

/-! # W2-I Static Mode-Driven Zero-RC / Zero-Alloc Lowering Tests

Covers:
1. Widened `modeFunDomain`, `modeProgramDomain`, `modeRhsInSet`, and
   `admitModeContract` (beyond `funDomain`'s `isDefault` / `Kind.shared`).
2. Static uniqueness (`rc = 1`), non-duplication of `Kind.unique false`,
   non-escape of `Mode.borrowed false` (OxCaml `local_`), and `Kind.region`
   frame-scoped allocations + bulk `RegionHeap.exitFrame` reclamation.
3. 100% static RC/COW/branch elision (`elideModeCode` / `elideModeMap`) on
   `@unique` and `@borrowed` array & struct kernels, with exact `RcStats` checks.
4. Fail-closed `@[no_rc]` and `@[no_alloc]` `DefAsserts` checks returning typed
   `ContractError` (positive + negative plant-a-bug controls, including `natCells = true`).
5. Certified `withSplitUnique` & recursive 4-way `SplitTree` disjoint sub-slice
   mutation (exact pointwise results, parallel commutation, `rc = 1`, zero alloc,
   plus negative overlap/OOB/RC controls).
6. `#guard_msgs in #print axioms` fences on every capstone theorem. -/

set_option autoImplicit false

set_option compiler.extract_closed false

namespace IxCCTests.Own.Plain.ModeLoweringTests

open IxCC IxCC.Own IxCC.Own.Plain
open IxCC.Own.ModeLower
open IxCC.Own.Plain.ModeElide
open IxCC.Own.SplitUnique

/-! ## Axiom fences on all W2-I capstone theorems -/

/-- info: 'IxCC.Own.Plain.funDomain_implies_modeFunDomain' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Own.Plain.funDomain_implies_modeFunDomain

/-- info: 'IxCC.Own.Plain.programDomain_implies_modeProgramDomain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.programDomain_implies_modeProgramDomain

/-- info: 'IxCC.Own.Plain.admitModeContract_implies_admitContract' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Own.Plain.admitModeContract_implies_admitContract

/-- info: 'IxCC.Own.Proof.ModeLower.modeCheck_rc1_exclusive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Proof.ModeLower.modeCheck_rc1_exclusive

/-- info: 'IxCC.Own.Proof.ModeLower.modeCtx_inc_rejects_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Proof.ModeLower.modeCtx_inc_rejects_local

/-- info: 'IxCC.Own.Proof.ModeLower.modeCtx_return_rejects_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Proof.ModeLower.modeCtx_return_rejects_local

/-- info: 'IxCC.Own.Proof.ModeLower.modeCtx_ctor_rejects_freeze_unique_false' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Proof.ModeLower.modeCtx_ctor_rejects_freeze_unique_false

/-- info: 'IxCC.Own.Proof.ModeLower.regionHeap_exitFrame_reclaims' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Proof.ModeLower.regionHeap_exitFrame_reclaims

/-- info: 'IxCC.Own.Plain.Proof.ModeElide.erase_elideModeCode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.Proof.ModeElide.erase_elideModeCode

/-- info: 'IxCC.Own.Plain.Proof.ModeElide.evalEnsureUnique_of_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.Proof.ModeElide.evalEnsureUnique_of_unique

/-- info: 'IxCC.Own.Plain.Proof.ModeElide.evalResetMask_uniq_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.Proof.ModeElide.evalResetMask_uniq_eq

/-- info: 'IxCC.Own.Plain.Proof.ModeElide.checkOwnNoRcE_implies_checkSemanticNoRc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.Proof.ModeElide.checkOwnNoRcE_implies_checkSemanticNoRc

/-- info: 'IxCC.Own.Plain.Proof.ModeElide.noAlloc_eval_size_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.Proof.ModeElide.noAlloc_eval_size_eq

/-- info: 'IxCC.Own.Proof.SplitUnique.withSplitUnique_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Proof.SplitUnique.withSplitUnique_spec

/-- info: 'IxCC.Own.Proof.SplitUnique.leavesOf_pairwise_disjoint' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Proof.SplitUnique.leavesOf_pairwise_disjoint

/-- info: 'IxCC.Own.Proof.SplitUnique.splitUnique_heap_rc1_zero_rc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Proof.SplitUnique.splitUnique_heap_rc1_zero_rc

/-! ## Shared test constructors & keys -/

private def boolFalseKey : Key.CtorKey := .src 9100
private def boolTrueKey : Key.CtorKey := .src 9101
private def pairKey : Key.CtorKey := .src 9102
private def uniqPairKey : Key.CtorKey := .src 9103
private def regionPairKey : Key.CtorKey := .src 9104

private def boolFalseCtor : Lam.CtorInfo := { key := boolFalseKey, tag := 0, arity := 0 }
private def boolTrueCtor : Lam.CtorInfo := { key := boolTrueKey, tag := 1, arity := 0 }
private def pairLamCtor : Lam.CtorInfo := { key := pairKey, tag := 0, arity := 2 }
private def pairFirCtor : Fir.CtorInfo :=
  { key := pairKey, tag := 0, nobj := 2, fieldKinds := [.shared, .shared] }
private def uniqPairFirCtor : Fir.CtorInfo :=
  { key := uniqPairKey, tag := 0, nobj := 2, fieldKinds := [.unique false, .unique true] }
private def regionPairFirCtor : Fir.CtorInfo :=
  { key := regionPairKey, tag := 0, nobj := 2, fieldKinds := [.region, .region] }

private def baseKnown : Lam.Known :=
  { boolFalse := some boolFalseKey, boolTrue := some boolTrueKey }

private def baseCtors : List Lam.CtorInfo :=
  [boolFalseCtor, boolTrueCtor, pairLamCtor]

/-! ## 1. Widened `modeFunDomain` / `modeProgramDomain` / `admitModeContract` -/

private def uniqPairFun : Fir.Fun :=
  { key := .const 100 []
    params := [(0, .tobj), (1, .tobj)]
    contracts := [.unique, .borrowed]
    result := .unique
    body := .bind 2 (.ctor uniqPairFirCtor [.var 0, .var 1]) (.ret (.var 2)) }

private def uniqPairProg : Fir.Program :=
  { funs := Src.NatMap.ofDense [uniqPairFun]
    size := 1, exports := []
    ctors := baseCtors, known := baseKnown }

-- Narrow `funDomain` rejects `@unique`/`@borrowed` and `Kind.unique` fields.
private def _guard_1 (_ : Unit) : Bool :=
  funDomain uniqPairFun == false
private def _guard_2 (_ : Unit) : Bool :=
  programDomain uniqPairProg == false

-- Widened `modeFunDomain` and `modeProgramDomain` accept them!
private def _guard_3 (_ : Unit) : Bool :=
  modeFunDomain uniqPairFun == true
private def _guard_4 (_ : Unit) : Bool :=
  modeProgramDomain uniqPairProg == true

-- `admitModeContract` accepts with honoured signatures and rejects unhonoured `@unique` result!
private def _guard_5 (_ : Unit) : Bool :=
  (admitModeContract uniqPairProg uniqPairFun "uniqPairFun" false
    (some ([false, true], [true, false], true))).isOk == true
private def _guard_6 (_ : Unit) : Bool :=
  (admitModeContract uniqPairProg uniqPairFun "uniqPairFun" false
    (some ([false, true], [true, false], false))).isOk == false
-- Exported entry point cannot claim `@unique`/`@borrowed` parameters!
private def _guard_7 (_ : Unit) : Bool :=
  (admitModeContract uniqPairProg uniqPairFun "uniqPairFun" true
    (some ([false, false], [false, false], true))).isOk == false

/-! ## 2. `ModeLower`: static `rc = 1`, non-escape (`local_`), `Kind.region` frame -/

private def localReadSig : FunModeSig :=
  { params := [{ mode := .borrowed false, kind := .shared }]
    result := .shared, resultMode := .owned, regionFrame := false }

-- Positive: reading a `Mode.borrowed false` parameter via `proj` and returning a scalar succeeds!
private def localReadOk : Plain.Code :=
  .bind 1 (.proj 0 pairKey 0) (.bind 2 (.prim .natAdd [.var 1, .lit (.nat 1)]) (.ret (.var 2)))
private def _guard_8 (_ : Unit) : Bool :=
  (checkModeFun .leaf false "localReadOk"
    { key := .const 101 [], params := [(0, .tobj)], body := .trap } localReadSig localReadOk).isOk == true

-- Negative: returning a `Mode.borrowed false` (`local_`) parameter fails!
private def _guard_9 (_ : Unit) : Bool :=
  (checkModeFun .leaf false "localEscRet"
    { key := .const 102 [], params := [(0, .tobj)], body := .trap } localReadSig (.ret (.var 0))).isOk == false

-- Negative: laundering a `Mode.borrowed false` parameter through `proj` and returning fails!
private def localLaunderRet : Plain.Code :=
  .bind 1 (.proj 0 pairKey 0) (.ret (.var 1))
private def _guard_10 (_ : Unit) : Bool :=
  (checkModeFun .leaf false "localLaunder"
    { key := .const 103 [], params := [(0, .tobj)], body := .trap } localReadSig localLaunderRet).isOk == false

-- Negative: `inc` on a `Mode.borrowed false` parameter fails!
private def _guard_11 (_ : Unit) : Bool :=
  (checkModeFun .leaf false "localInc"
    { key := .const 104 [], params := [(0, .tobj)], body := .trap } localReadSig
    (.act (.inc 0 1) (.ret (.lit (.nat 0))))).isOk == false

-- Negative: storing `Mode.borrowed false` inside a `Kind.shared` constructor cell fails!
private def _guard_12 (_ : Unit) : Bool :=
  (checkModeFun .leaf false "localStore"
    { key := .const 105 [], params := [(0, .tobj)], body := .trap } localReadSig
    (.bind 1 (.ctor pairFirCtor [.var 0, .lit (.nat 0)]) (.ret (.var 1)))).isOk == false

-- Negative: passing `Mode.borrowed false` to an `owned` callee parameter fails!
private def ownedCalleeSig : FunModeSig :=
  { params := [{ mode := .owned, kind := .shared }], result := .shared }
private def calleeMap : ModeSigMap := Src.NatMap.insert .leaf 10 ownedCalleeSig
private def _guard_13 (_ : Unit) : Bool :=
  (checkModeFun calleeMap false "localToOwned"
    { key := .const 106 [], params := [(0, .tobj)], body := .trap } localReadSig
    (.bind 1 (.call 10 [.var 0]) (.ret (.var 1)))).isOk == false

-- Positive: `Kind.region` frame-scoped allocation used and discarded locally succeeds!
private def regionSig : FunModeSig :=
  { params := [{ mode := .borrowed true, kind := .shared }], result := .shared, regionFrame := true }
private def regionOkBody : Plain.Code :=
  .bind 1 (.ctor regionPairFirCtor [.lit (.nat 10), .lit (.nat 20)]) <|
  .bind 2 (.proj 1 regionPairKey 0) <|
  .bind 3 (.prim .natAdd [.var 2, .lit (.nat 1)]) <|
  .ret (.var 3)
private def _guard_14 (_ : Unit) : Bool :=
  (checkModeFun .leaf false "regionOk"
    { key := .const 107 [], params := [(0, .tobj)], body := .trap } regionSig regionOkBody).isOk == true

-- Negative: returning a `Kind.region` frame-scoped allocation fails!
private def regionEscBody : Plain.Code :=
  .bind 1 (.ctor regionPairFirCtor [.lit (.nat 10), .lit (.nat 20)]) (.ret (.var 1))
private def _guard_15 (_ : Unit) : Bool :=
  (checkModeFun .leaf false "regionEsc"
    { key := .const 108 [], params := [(0, .tobj)], body := .trap } regionSig regionEscBody).isOk == false

-- Negative: duplicating (`inc`) a `Kind.unique false` parameter fails!
private def uniqNonDupSig : FunModeSig :=
  { params := [{ mode := .owned, kind := .unique false }], result := .unique false }
private def _guard_16 (_ : Unit) : Bool :=
  (checkModeFun .leaf false "uniqDup"
    { key := .const 109 [], params := [(0, .tobj)], body := .trap } uniqNonDupSig
    (.act (.inc 0 1) (.ret (.var 0)))).isOk == false

-- Positive: `RegionHeap.exitFrame` bulk-reclaims depth `≥ 1` cells and preserves depth `0`!
private def testRHeap : RegionHeap false :=
  let (r0, h1) := ({} : RegionHeap false).allocRegion 0 { ctor := pairFirCtor, fields := [.lit (.nat 1), .lit (.nat 2)] }
  let (r1, h2) := h1.allocRegion 1 { ctor := pairFirCtor, fields := [.lit (.nat 3), .lit (.nat 4)] }
  let _ := (r0, r1)
  h2
private def _guard_17 (_ : Unit) : Bool :=
  (testRHeap.exitFrame 1).cell? 0 == testRHeap.cell? 0
private def _guard_18 (_ : Unit) : Bool :=
  (testRHeap.exitFrame 1).cell? 1 == some .dead

/-! ## 3. 100% static RC/COW/branch elision (`elideModeCode`) -/

-- `@unique` array update kernel with redundant `ensureUnique` + `inc`/`dec` on `@borrowed` arg:
private def uniqArrKernelPre : Plain.Code :=
  .act (.inc 1 1) <|
  .ensureUnique 2 0 <|
  .bind 3 (.prim (.arr .set) [.var 2, .lit (.nat 0), .lit (.nat 99)]) <|
  .act (.dec 1) <|
  .ret (.var 3)

private def uniqArrCtx : DeepCtx :=
  DeepCtx.entryWith [0, 1] [false, true] [true, false] [true, false]

private def uniqArrKernelElided : Plain.Code :=
  elideModeCode uniqArrCtx .leaf .leaf .leaf .leaf baseCtors baseKnown .leaf .leaf false uniqArrKernelPre

-- Before elision: `incs = 1`, `decs = 1`, `ensureUniques = 1`!
private def _guard_19 (_ : Unit) : Bool :=
  (codeRcStats uniqArrKernelPre).incs == 1
private def _guard_20 (_ : Unit) : Bool :=
  (codeRcStats uniqArrKernelPre).decs == 1
private def _guard_21 (_ : Unit) : Bool :=
  (codeRcStats uniqArrKernelPre).ensureUniques == 1

-- After elision: 100% eliminated (`zeroAllRc = true` AND `zeroDynamicRc = true`)!
private def _guard_22 (_ : Unit) : Bool :=
  (codeRcStats uniqArrKernelElided).zeroDynamicRc == true
private def _guard_23 (_ : Unit) : Bool :=
  (codeRcStats uniqArrKernelElided).zeroAllRc == true
private def _guard_24 (_ : Unit) : Bool :=
  codeNoDynamicRcB uniqArrKernelElided == true

-- `@unique` struct `reset`/`reuse` promoted from dynamic (`false`) to static (`true`):
private def uniqStructPre : Plain.Code :=
  .case 0
    [ .mk pairKey
        (.bind 1 (.proj 0 pairKey 0) <|
         .reset 0 0 pairFirCtor [some 1, none] false <|
         .reuse 2 0 pairFirCtor [.var 1, .lit (.nat 7)] false <|
         .ret (.var 2)) ]
    none

private def uniqStructCtx : DeepCtx :=
  DeepCtx.entryWith [0] [false] [true] [true]

private def uniqStructElided : Plain.Code :=
  elideModeCode uniqStructCtx .leaf .leaf .leaf .leaf baseCtors baseKnown .leaf .leaf false uniqStructPre

private def _guard_25 (_ : Unit) : Bool :=
  (codeRcStats uniqStructPre).dynResets == 1
private def _guard_26 (_ : Unit) : Bool :=
  (codeRcStats uniqStructPre).dynReuses == 1
private def _guard_27 (_ : Unit) : Bool :=
  (codeRcStats uniqStructElided).dynResets == 0
private def _guard_28 (_ : Unit) : Bool :=
  (codeRcStats uniqStructElided).dynReuses == 0
private def _guard_29 (_ : Unit) : Bool :=
  (codeRcStats uniqStructElided).staticResets == 1
private def _guard_30 (_ : Unit) : Bool :=
  (codeRcStats uniqStructElided).staticReuses == 1
private def _guard_31 (_ : Unit) : Bool :=
  codeNoDynamicRcB uniqStructElided == true

/-! ## 4. Fail-closed `@[no_rc]` & `@[no_alloc]` `DefAsserts` checks (`ContractError`) -/

private def noAllocFirBody : Fir.Code :=
  .bind 1 (.prim (.arr .size) [.var 0]) <|
  .bind 2 (.prim .natAdd [.var 1, .lit (.nat 1)]) <|
  .ret (.var 2)

private def noAllocCode : Plain.Code :=
  .bind 1 (.prim (.arr .size) [.var 0]) <|
  .bind 2 (.prim .natAdd [.var 1, .lit (.nat 1)]) <|
  .ret (.var 2)

private def noAllocProg : Fir.Program :=
  { funs := Src.NatMap.ofDense [{ key := .const 200 [], params := [(0, .tobj)], body := noAllocFirBody }]
    size := 1, exports := []
    ctors := baseCtors, known := baseKnown }

private def noAllocAsserts : Src.NatMap _root_.Ixon.DefAsserts :=
  Src.NatMap.insert .leaf 200 { alloc := .noAlloc }

private def noRcAsserts : Src.NatMap _root_.Ixon.DefAsserts :=
  Src.NatMap.insert .leaf 200 { alloc := .noRc }

private def borrow0 : BorrowSigs := Src.NatMap.insert .leaf 0 [true]

-- Positive: borrowed read-only array kernel passes both `@[no_rc]` and strict `@[no_alloc]`!
private def _guard_32 (_ : Unit) : Bool :=
  (checkOwnNoRcE noAllocProg (Src.NatMap.insert .leaf 0 noAllocCode)
    (Src.NatSet.insert .leaf 0) borrow0 .leaf .leaf .leaf .leaf false).isOk == true
private def _guard_33 (_ : Unit) : Bool :=
  (checkOwnNoAllocE noAllocProg (Src.NatMap.insert .leaf 0 noAllocCode)
    (Src.NatSet.insert .leaf 0) borrow0 .leaf .leaf .leaf .leaf false true).isOk == true
private def _guard_34 (_ : Unit) : Bool :=
  (enforceDefAssertsE noAllocProg (Src.NatMap.insert .leaf 0 noAllocCode)
    noAllocAsserts borrow0 .leaf .leaf .leaf .leaf false true).isOk == true

-- Positive: `@unique` in-place array set kernel passes `@[no_rc]` AND non-strict `@[no_alloc]`!
private def uniqSetFir : Fir.Code :=
  .bind 1 (.prim (.arr .set) [.var 0, .lit (.nat 0), .lit (.nat 42)]) (.ret (.var 1))
private def uniqSetCode : Plain.Code :=
  .bind 1 (.prim (.arr .set) [.var 0, .lit (.nat 0), .lit (.nat 42)]) (.ret (.var 1))
private def uniqSetProg : Fir.Program :=
  { funs := Src.NatMap.ofDense [{ key := .const 200 [], params := [(0, .tobj)], body := uniqSetFir }]
    size := 1, exports := []
    ctors := baseCtors, known := baseKnown }
private def uniq0 : UniqSigs := Src.NatMap.insert .leaf 0 ([true], true)
private def _guard_35 (_ : Unit) : Bool :=
  (enforceDefAssertsE uniqSetProg (Src.NatMap.insert .leaf 0 uniqSetCode)
    noRcAsserts .leaf uniq0 uniq0 .leaf .leaf false false).isOk == true
private def _guard_36 (_ : Unit) : Bool :=
  (enforceDefAssertsE uniqSetProg (Src.NatMap.insert .leaf 0 uniqSetCode)
    noAllocAsserts .leaf uniq0 uniq0 .leaf .leaf false false).isOk == true
-- Strict `@[no_alloc]` (literal `H'.size = H.size`) rejects `.set`!
private def _guard_37 (_ : Unit) : Bool :=
  (enforceDefAssertsE uniqSetProg (Src.NatMap.insert .leaf 0 uniqSetCode)
    noAllocAsserts .leaf uniq0 uniq0 .leaf .leaf false true).isOk == false

-- Negative: injecting `.inc`, `.ensureUnique`, dynamic `.reset`, or `.ctor` fails with `ContractError`!
private def _guard_38 (_ : Unit) : Bool :=
  (checkOwnNoRcCodeE "badInc" .leaf .leaf uniqArrCtx
    (.act (.inc 0 1) (.ret (.var 0)))).isOk == false
private def _guard_39 (_ : Unit) : Bool :=
  (checkOwnNoRcCodeE "badCOW" .leaf .leaf uniqArrCtx
    (.ensureUnique 2 0 (.ret (.var 2)))).isOk == false
private def _guard_40 (_ : Unit) : Bool :=
  (checkOwnNoRcCodeE "badDynReset" .leaf .leaf uniqStructCtx
    (.reset 0 0 pairFirCtor [none, none] false (.dropSlot 0 (.ret (.lit (.nat 0)))))).isOk == false
private def _guard_41 (_ : Unit) : Bool :=
  (checkOwnNoAllocBodyE "badCtor" .leaf false false
    (.bind 1 (.ctor pairFirCtor [.lit (.nat 0), .lit (.nat 1)]) (.ret (.var 1)))).isOk == false
private def _guard_42 (_ : Unit) : Bool :=
  (checkOwnNoAllocBodyE "badPush" .leaf false false
    (.bind 1 (.prim (.arr .push) [.var 0, .lit (.nat 1)]) (.ret (.var 1)))).isOk == false
-- Negative: big-`Nat` allocation under `natCells = true` fails `@[no_alloc]`!
private def _guard_43 (_ : Unit) : Bool :=
  (checkOwnNoAllocBodyE "badBigNat" .leaf true false
    (.bind 1 (.prim .natAdd [.var 0, .lit (.nat 1)]) (.ret (.var 1)))).isOk == false

/-! ## 5. `withSplitUnique` & 4-way recursive `SplitTree` tests -/

private def sampleArr : Array Nat := #[1, 2, 3, 4, 10, 20, 30, 40]
private def leftMul2 : SliceProg := .mapMul 0 4 2
private def rightAdd100 : SliceProg := .mapAdd 4 8 100

-- Positive: disjoint two-half mutation produces exact expected array and commutes!
private def _guard_44 (_ : Unit) : Bool :=
  match withSplitUnique sampleArr 4 leftMul2 rightAdd100 with | .ok a => a == #[2, 4, 6, 8, 110, 120, 130, 140] | .error _ => false
private def _guard_45 (_ : Unit) : Bool :=
  evalSliceProg leftMul2 (evalSliceProg rightAdd100 sampleArr) ==
         evalSliceProg rightAdd100 (evalSliceProg leftMul2 sampleArr)

-- Positive: 4-way balanced `SplitTree` simulating 4 parallel NTT / `ThreadShell` workers!
private def tree4Way : SplitTree :=
  .split 4
    (.split 2 (.leaf (.mapAdd 0 2 10)) (.leaf (.mapMul 2 4 3)))
    (.split 6 (.leaf (.swapIdx 4 5)) (.leaf (.writeIdx 7 999)))
private def _guard_46 (_ : Unit) : Bool :=
  (checkSplitTree { loc := 0, start := 0, stop := 8 } tree4Way).isOk == true
private def _guard_47 (_ : Unit) : Bool :=
  evalSplitTree tree4Way sampleArr == #[11, 12, 9, 12, 20, 10, 30, 999]
private def _guard_48 (_ : Unit) : Bool :=
  (leavesOf { loc := 0, start := 0, stop := 8 } tree4Way).length == 4

-- Positive: `withSplitUnique` worker contract passes on zero-RC / zero-alloc code!
private def _guard_49 (_ : Unit) : Bool :=
  (checkSplitUniqueContract
    { loc := 0, start := 0, stop := 4 }
    { loc := 0, start := 4, stop := 8 }
    uniqSetCode uniqSetCode).isOk == true

-- Negative: out-of-bounds write, invalid split index, overlapping slices, and RC op in worker all fail!
private def _guard_50 (_ : Unit) : Bool :=
  (withSplitUnique sampleArr 4 (.writeIdx 4 0) .skip).isOk == false
private def _guard_51 (_ : Unit) : Bool :=
  (withSplitUnique sampleArr 9 .skip .skip).isOk == false
private def _guard_52 (_ : Unit) : Bool :=
  (checkSplitUniqueContract
    { loc := 0, start := 0, stop := 5 }
    { loc := 0, start := 4, stop := 8 }
    uniqSetCode uniqSetCode).isOk == false
private def _guard_53 (_ : Unit) : Bool :=
  (checkSplitUniqueContract
    { loc := 0, start := 0, stop := 4 }
    { loc := 0, start := 4, stop := 8 }
    (.act (.inc 0 1) (.ret (.var 0))) uniqSetCode).isOk == false


/-- Compiled entry point for `tests-guards` (replaces elaboration-time `#guard`s). -/
def runChecks : IO (Nat × Nat) := do
  let r ← IxCCTests.GuardRunner.Runner.new "Own.Plain.ModeLoweringTests"
  r.check "L129" (_guard_1 ())
  r.check "L130" (_guard_2 ())
  r.check "L133" (_guard_3 ())
  r.check "L134" (_guard_4 ())
  r.check "L137" (_guard_5 ())
  r.check "L139" (_guard_6 ())
  r.check "L142" (_guard_7 ())
  r.check "L154" (_guard_8 ())
  r.check "L158" (_guard_9 ())
  r.check "L164" (_guard_10 ())
  r.check "L168" (_guard_11 ())
  r.check "L173" (_guard_12 ())
  r.check "L181" (_guard_13 ())
  r.check "L193" (_guard_14 ())
  r.check "L199" (_guard_15 ())
  r.check "L205" (_guard_16 ())
  r.check "L215" (_guard_17 ())
  r.check "L216" (_guard_18 ())
  r.check "L235" (_guard_19 ())
  r.check "L236" (_guard_20 ())
  r.check "L237" (_guard_21 ())
  r.check "L240" (_guard_22 ())
  r.check "L241" (_guard_23 ())
  r.check "L242" (_guard_24 ())
  r.check "L260" (_guard_25 ())
  r.check "L261" (_guard_26 ())
  r.check "L262" (_guard_27 ())
  r.check "L263" (_guard_28 ())
  r.check "L264" (_guard_29 ())
  r.check "L265" (_guard_30 ())
  r.check "L266" (_guard_31 ())
  r.check "L294" (_guard_32 ())
  r.check "L296" (_guard_33 ())
  r.check "L298" (_guard_34 ())
  r.check "L311" (_guard_35 ())
  r.check "L313" (_guard_36 ())
  r.check "L316" (_guard_37 ())
  r.check "L320" (_guard_38 ())
  r.check "L322" (_guard_39 ())
  r.check "L324" (_guard_40 ())
  r.check "L326" (_guard_41 ())
  r.check "L328" (_guard_42 ())
  r.check "L331" (_guard_43 ())
  r.check "L341" (_guard_44 ())
  r.check "L342" (_guard_45 ())
  r.check "L350" (_guard_46 ())
  r.check "L351" (_guard_47 ())
  r.check "L352" (_guard_48 ())
  r.check "L355" (_guard_49 ())
  r.check "L361" (_guard_50 ())
  r.check "L362" (_guard_51 ())
  r.check "L363" (_guard_52 ())
  r.check "L367" (_guard_53 ())
  r.finish

end IxCCTests.Own.Plain.ModeLoweringTests
