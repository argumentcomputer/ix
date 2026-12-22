import IxCC.Own.Kind
import IxCC.Own.Plain.Check
import IxCC.Own.ModeLower
import IxCC.Own.Proof.ModeLower
import IxCC.Own.Plain.ModeElide
import IxCC.Own.Plain.Proof.ModeElide
import IxCC.Own.SplitUnique
import IxCC.Own.Proof.SplitUnique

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
#guard funDomain uniqPairFun == false
#guard programDomain uniqPairProg == false

-- Widened `modeFunDomain` and `modeProgramDomain` accept them!
#guard modeFunDomain uniqPairFun == true
#guard modeProgramDomain uniqPairProg == true

-- `admitModeContract` accepts with honoured signatures and rejects unhonoured `@unique` result!
#guard (admitModeContract uniqPairProg uniqPairFun "uniqPairFun" false
  (some ([false, true], [true, false], true))).isOk == true
#guard (admitModeContract uniqPairProg uniqPairFun "uniqPairFun" false
  (some ([false, true], [true, false], false))).isOk == false
-- Exported entry point cannot claim `@unique`/`@borrowed` parameters!
#guard (admitModeContract uniqPairProg uniqPairFun "uniqPairFun" true
  (some ([false, false], [false, false], true))).isOk == false

/-! ## 2. `ModeLower`: static `rc = 1`, non-escape (`local_`), `Kind.region` frame -/

private def localReadSig : FunModeSig :=
  { params := [{ mode := .borrowed false, kind := .shared }]
    result := .shared, resultMode := .owned, regionFrame := false }

-- Positive: reading a `Mode.borrowed false` parameter via `proj` and returning a scalar succeeds!
private def localReadOk : Plain.Code :=
  .bind 1 (.proj 0 pairKey 0) (.bind 2 (.prim .natAdd [.var 1, .lit (.nat 1)]) (.ret (.var 2)))
#guard (checkModeFun .leaf false "localReadOk"
  { key := .const 101 [], params := [(0, .tobj)], body := .trap } localReadSig localReadOk).isOk == true

-- Negative: returning a `Mode.borrowed false` (`local_`) parameter fails!
#guard (checkModeFun .leaf false "localEscRet"
  { key := .const 102 [], params := [(0, .tobj)], body := .trap } localReadSig (.ret (.var 0))).isOk == false

-- Negative: laundering a `Mode.borrowed false` parameter through `proj` and returning fails!
private def localLaunderRet : Plain.Code :=
  .bind 1 (.proj 0 pairKey 0) (.ret (.var 1))
#guard (checkModeFun .leaf false "localLaunder"
  { key := .const 103 [], params := [(0, .tobj)], body := .trap } localReadSig localLaunderRet).isOk == false

-- Negative: `inc` on a `Mode.borrowed false` parameter fails!
#guard (checkModeFun .leaf false "localInc"
  { key := .const 104 [], params := [(0, .tobj)], body := .trap } localReadSig
  (.act (.inc 0 1) (.ret (.lit (.nat 0))))).isOk == false

-- Negative: storing `Mode.borrowed false` inside a `Kind.shared` constructor cell fails!
#guard (checkModeFun .leaf false "localStore"
  { key := .const 105 [], params := [(0, .tobj)], body := .trap } localReadSig
  (.bind 1 (.ctor pairFirCtor [.var 0, .lit (.nat 0)]) (.ret (.var 1)))).isOk == false

-- Negative: passing `Mode.borrowed false` to an `owned` callee parameter fails!
private def ownedCalleeSig : FunModeSig :=
  { params := [{ mode := .owned, kind := .shared }], result := .shared }
private def calleeMap : ModeSigMap := Src.NatMap.insert .leaf 10 ownedCalleeSig
#guard (checkModeFun calleeMap false "localToOwned"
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
#guard (checkModeFun .leaf false "regionOk"
  { key := .const 107 [], params := [(0, .tobj)], body := .trap } regionSig regionOkBody).isOk == true

-- Negative: returning a `Kind.region` frame-scoped allocation fails!
private def regionEscBody : Plain.Code :=
  .bind 1 (.ctor regionPairFirCtor [.lit (.nat 10), .lit (.nat 20)]) (.ret (.var 1))
#guard (checkModeFun .leaf false "regionEsc"
  { key := .const 108 [], params := [(0, .tobj)], body := .trap } regionSig regionEscBody).isOk == false

-- Negative: duplicating (`inc`) a `Kind.unique false` parameter fails!
private def uniqNonDupSig : FunModeSig :=
  { params := [{ mode := .owned, kind := .unique false }], result := .unique false }
#guard (checkModeFun .leaf false "uniqDup"
  { key := .const 109 [], params := [(0, .tobj)], body := .trap } uniqNonDupSig
  (.act (.inc 0 1) (.ret (.var 0)))).isOk == false

-- Positive: `RegionHeap.exitFrame` bulk-reclaims depth `≥ 1` cells and preserves depth `0`!
private def testRHeap : RegionHeap false :=
  let (r0, h1) := ({} : RegionHeap false).allocRegion 0 { ctor := pairFirCtor, fields := [.lit (.nat 1), .lit (.nat 2)] }
  let (r1, h2) := h1.allocRegion 1 { ctor := pairFirCtor, fields := [.lit (.nat 3), .lit (.nat 4)] }
  let _ := (r0, r1)
  h2
#guard (testRHeap.exitFrame 1).cell? 0 == testRHeap.cell? 0
#guard (testRHeap.exitFrame 1).cell? 1 == some .dead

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
#guard (codeRcStats uniqArrKernelPre).incs == 1
#guard (codeRcStats uniqArrKernelPre).decs == 1
#guard (codeRcStats uniqArrKernelPre).ensureUniques == 1

-- After elision: 100% eliminated (`zeroAllRc = true` AND `zeroDynamicRc = true`)!
#guard (codeRcStats uniqArrKernelElided).zeroDynamicRc == true
#guard (codeRcStats uniqArrKernelElided).zeroAllRc == true
#guard codeNoDynamicRcB uniqArrKernelElided == true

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

#guard (codeRcStats uniqStructPre).dynResets == 1
#guard (codeRcStats uniqStructPre).dynReuses == 1
#guard (codeRcStats uniqStructElided).dynResets == 0
#guard (codeRcStats uniqStructElided).dynReuses == 0
#guard (codeRcStats uniqStructElided).staticResets == 1
#guard (codeRcStats uniqStructElided).staticReuses == 1
#guard codeNoDynamicRcB uniqStructElided == true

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
#guard (checkOwnNoRcE noAllocProg (Src.NatMap.insert .leaf 0 noAllocCode)
  (Src.NatSet.insert .leaf 0) borrow0 .leaf .leaf .leaf .leaf false).isOk == true
#guard (checkOwnNoAllocE noAllocProg (Src.NatMap.insert .leaf 0 noAllocCode)
  (Src.NatSet.insert .leaf 0) borrow0 .leaf .leaf .leaf .leaf false true).isOk == true
#guard (enforceDefAssertsE noAllocProg (Src.NatMap.insert .leaf 0 noAllocCode)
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
#guard (enforceDefAssertsE uniqSetProg (Src.NatMap.insert .leaf 0 uniqSetCode)
  noRcAsserts .leaf uniq0 uniq0 .leaf .leaf false false).isOk == true
#guard (enforceDefAssertsE uniqSetProg (Src.NatMap.insert .leaf 0 uniqSetCode)
  noAllocAsserts .leaf uniq0 uniq0 .leaf .leaf false false).isOk == true
-- Strict `@[no_alloc]` (literal `H'.size = H.size`) rejects `.set`!
#guard (enforceDefAssertsE uniqSetProg (Src.NatMap.insert .leaf 0 uniqSetCode)
  noAllocAsserts .leaf uniq0 uniq0 .leaf .leaf false true).isOk == false

-- Negative: injecting `.inc`, `.ensureUnique`, dynamic `.reset`, or `.ctor` fails with `ContractError`!
#guard (checkOwnNoRcCodeE "badInc" .leaf .leaf uniqArrCtx
  (.act (.inc 0 1) (.ret (.var 0)))).isOk == false
#guard (checkOwnNoRcCodeE "badCOW" .leaf .leaf uniqArrCtx
  (.ensureUnique 2 0 (.ret (.var 2)))).isOk == false
#guard (checkOwnNoRcCodeE "badDynReset" .leaf .leaf uniqStructCtx
  (.reset 0 0 pairFirCtor [none, none] false (.dropSlot 0 (.ret (.lit (.nat 0)))))).isOk == false
#guard (checkOwnNoAllocBodyE "badCtor" .leaf false false
  (.bind 1 (.ctor pairFirCtor [.lit (.nat 0), .lit (.nat 1)]) (.ret (.var 1)))).isOk == false
#guard (checkOwnNoAllocBodyE "badPush" .leaf false false
  (.bind 1 (.prim (.arr .push) [.var 0, .lit (.nat 1)]) (.ret (.var 1)))).isOk == false
-- Negative: big-`Nat` allocation under `natCells = true` fails `@[no_alloc]`!
#guard (checkOwnNoAllocBodyE "badBigNat" .leaf true false
  (.bind 1 (.prim .natAdd [.var 0, .lit (.nat 1)]) (.ret (.var 1)))).isOk == false

/-! ## 5. `withSplitUnique` & 4-way recursive `SplitTree` tests -/

private def sampleArr : Array Nat := #[1, 2, 3, 4, 10, 20, 30, 40]
private def leftMul2 : SliceProg := .mapMul 0 4 2
private def rightAdd100 : SliceProg := .mapAdd 4 8 100

-- Positive: disjoint two-half mutation produces exact expected array and commutes!
#guard match withSplitUnique sampleArr 4 leftMul2 rightAdd100 with | .ok a => a == #[2, 4, 6, 8, 110, 120, 130, 140] | .error _ => false
#guard evalSliceProg leftMul2 (evalSliceProg rightAdd100 sampleArr) ==
       evalSliceProg rightAdd100 (evalSliceProg leftMul2 sampleArr)

-- Positive: 4-way balanced `SplitTree` simulating 4 parallel NTT / `ThreadShell` workers!
private def tree4Way : SplitTree :=
  .split 4
    (.split 2 (.leaf (.mapAdd 0 2 10)) (.leaf (.mapMul 2 4 3)))
    (.split 6 (.leaf (.swapIdx 4 5)) (.leaf (.writeIdx 7 999)))
#guard (checkSplitTree { loc := 0, start := 0, stop := 8 } tree4Way).isOk == true
#guard evalSplitTree tree4Way sampleArr == #[11, 12, 9, 12, 20, 10, 30, 999]
#guard (leavesOf { loc := 0, start := 0, stop := 8 } tree4Way).length == 4

-- Positive: `withSplitUnique` worker contract passes on zero-RC / zero-alloc code!
#guard (checkSplitUniqueContract
  { loc := 0, start := 0, stop := 4 }
  { loc := 0, start := 4, stop := 8 }
  uniqSetCode uniqSetCode).isOk == true

-- Negative: out-of-bounds write, invalid split index, overlapping slices, and RC op in worker all fail!
#guard (withSplitUnique sampleArr 4 (.writeIdx 4 0) .skip).isOk == false
#guard (withSplitUnique sampleArr 9 .skip .skip).isOk == false
#guard (checkSplitUniqueContract
  { loc := 0, start := 0, stop := 5 }
  { loc := 0, start := 4, stop := 8 }
  uniqSetCode uniqSetCode).isOk == false
#guard (checkSplitUniqueContract
  { loc := 0, start := 0, stop := 4 }
  { loc := 0, start := 4, stop := 8 }
  (.act (.inc 0 1) (.ret (.var 0))) uniqSetCode).isOk == false

end IxCCTests.Own.Plain.ModeLoweringTests
