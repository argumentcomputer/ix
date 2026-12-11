import IxCC.Own.Plain.Proof.InPlace
import IxCC.Recheck.Proof.UnboxedCheck
import IxCC.Recheck.DefAsserts
import IxCC.Cfg.Rc.ArrayPublic
import IxCC.Own.Plain.Live

/-!
# Wave-4 Performance Contract Tests (`@[in_place]` & `@[unboxed]`)

Verifies:
1. Standard-axiom fences (`#guard_msgs in #print axioms`) on
   `checkInPlace_sound`, `checkInPlaceCode_safe`, `checkInPlace_rejects_none_rcOwn`,
   `inPlaceForbiddenProcs_arr_contains_arrReuse`,
   `checkUnboxed_sound`, `funUnboxedFir_spec`,
   `funcHasBoxedOrTaggedFallback_false_spec`,
   `scalarPrimUnboxed_rejects_tagged_prims`, and
   `boxedOrTaggedProcs_arr_contains_arrReuse`.
2. Positive and fail-closed negative `#guard` suites for `@[in_place]`:
   - accepts static unique `reset`/`reuse` (`uniq = true`) and `isUniq` array
     `set`/`push`/`pop`/`copySlice` + 0-arity `ctor`,
   - rejects dynamic `reset`/`reuse` (`uniq = false`), `ensureUnique`,
     non-unique array `set`, allocating array constructors (`replicate`,
     `extract`, `ofList`, `toList`, `append`), fresh non-0-arity `ctor` alloc,
     non-`@[in_place]` callee, LIR dynamic fallback call (`isUniqueProc` /
     `ensureUniqId` / dynamic `resetWrapper`), array-route `arrReuseBase`
     dynamic procs (`arrIsUniqueProc`/`arrResetWrapper`/`arrReuseWrapper`),
     and immortal `rcOwn? = none`.
3. Positive and fail-closed negative `#guard` suites for `@[unboxed]`:
   - `shapeUnboxed` admits `.irr`/`.word`/bounded `.natLt`/`.enum`/packed `.arr`
     and rejects `.nat`/over-64-bit `.natLt`/`.data`/`.fn`/`.inter`/`.any`/boxed `.arr`,
   - `scalarPrimUnboxed` whitelists only raw-lowered `isNatRaw64`, supported
     `.word`, and raw comparison prims, rejecting `.natGcd`, `.natPow`,
     `.natShl`, unsupported `.word` ops, and tagged destinations,
   - accepts raw `.w64` / `.w32` / bounded `natLt` loop + packed array fixture
     passing real `arrLayoutOk` + `funUnboxedFir` + `checkUnboxed`,
   - rejects unbounded `.nat`, boxed `.arr`, `tagged ↔ raw` boundary coercion,
     `.fail .natOverflow`, boxed ctor allocator / boxed array op /
     `arrReuseUWrapper` LIR calls, and missing `arrLayout? = none` or `rcOwn? = none`.
4. `DefAsserts.arrayRcProcIds` & `DefAsserts.dynRcProcIds` coverage of array-route
   constructor reuse procedures at `Cfg.Rc.ArrayNative.arrReuseBase`.
-/

set_option autoImplicit false

namespace IxCCTests.Recheck.PerfContractTests

open IxCC
open IxCC.Own.Plain
open IxCC.Own.Plain.InPlace
open IxCC.Recheck.UnboxedCheck

/-! ## 1. Standard-axiom fences -/

/-- info: 'IxCC.Own.Plain.InPlace.checkInPlace_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Own.Plain.InPlace.checkInPlace_sound

/-- info: 'IxCC.Own.Plain.InPlace.checkInPlaceCode_safe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Own.Plain.InPlace.checkInPlaceCode_safe

/-- info: 'IxCC.Own.Plain.InPlace.checkInPlace_rejects_none_rcOwn' depends on axioms: [propext] -/
#guard_msgs in
#print axioms IxCC.Own.Plain.InPlace.checkInPlace_rejects_none_rcOwn

/-- info: 'IxCC.Own.Plain.InPlace.inPlaceForbiddenProcs_arr_contains_arrReuse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Own.Plain.InPlace.inPlaceForbiddenProcs_arr_contains_arrReuse

/-- info: 'IxCC.Recheck.UnboxedCheck.checkUnboxed_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Recheck.UnboxedCheck.checkUnboxed_sound

/-- info: 'IxCC.Recheck.UnboxedCheck.funUnboxedFir_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Recheck.UnboxedCheck.funUnboxedFir_spec

/-- info: 'IxCC.Recheck.UnboxedCheck.funcHasBoxedOrTaggedFallback_false_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Recheck.UnboxedCheck.funcHasBoxedOrTaggedFallback_false_spec

/-- info: 'IxCC.Recheck.UnboxedCheck.scalarPrimUnboxed_rejects_tagged_prims' depends on axioms: [propext] -/
#guard_msgs in
#print axioms IxCC.Recheck.UnboxedCheck.scalarPrimUnboxed_rejects_tagged_prims

/-- info: 'IxCC.Recheck.UnboxedCheck.boxedOrTaggedProcs_arr_contains_arrReuse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Recheck.UnboxedCheck.boxedOrTaggedProcs_arr_contains_arrReuse

/-! ## 2. `@[in_place]` positive & fail-closed negative controls -/

private def pairKey : Key.CtorKey := Key.CtorKey.src 100
private def pairLamInfo : Lam.CtorInfo := { key := pairKey, tag := 0, arity := 2 }
private def pairFirInfo : Fir.CtorInfo :=
  { key := pairKey, tag := 0, nobj := 2, fieldKinds := [.shared, .shared] }
private def unitKey : Key.CtorKey := Key.CtorKey.src 101
private def unitLamInfo : Lam.CtorInfo := { key := unitKey, tag := 0, arity := 0 }
private def unitFirInfo : Fir.CtorInfo :=
  { key := unitKey, tag := 0, nobj := 0, fieldKinds := [] }
private def testCtors : List Lam.CtorInfo := [pairLamInfo, unitLamInfo]
private def inPlaceSet0 : Src.NatSet := Src.NatSet.insert .leaf 0

/-- Context with a single statically-unique owned variable `v0` (known constructor `pairKey`). -/
private def ctxUniqPair : DeepCtx :=
  ((DeepCtx.entryWith [0] [false] [true] [true]).setCtor 0 pairKey)

/-- Context with a single statically-unique owned array `v0` + immediate index `v1` and value `v2`. -/
private def ctxUniqArr : DeepCtx :=
  let Γ := DeepCtx.entryWith [0, 1, 2] [false, false, false] [true, true, true] [true, true, true]
  (Γ.setImmDun 1).setImmDun 2

/-- Context with a shared (non-unique) owned array `v0` + immediate index `v1` and value `v2`. -/
private def ctxSharedArr : DeepCtx :=
  let Γ := DeepCtx.entryWith [0, 1, 2] [false, false, false] [false, true, true] [false, true, true]
  (Γ.setImmDun 1).setImmDun 2

-- (IP-1) Positive: static unique `reset` (uniq=true) + `reuse` (uniq=true) swapping pair fields
private def codeStaticResetReuse : Own.Plain.Code :=
  .bind 1 (.proj 0 pairKey 0) <|
  .bind 2 (.proj 0 pairKey 1) <|
  .reset 0 0 pairFirInfo [some 1, some 2] true <|
  .reuse 3 0 pairFirInfo [.var 2, .var 1] true <|
  .ret (.var 3)

#guard (checkInPlaceCode inPlaceSet0 .leaf ctxUniqPair codeStaticResetReuse
  .leaf .leaf .leaf false false testCtors {}).isOk == true

-- (IP-2) Positive: statically unique `isUniq` array `.set`, `.push`, `.pop`, `.copySlice`
private def codeArrSetUniq : Own.Plain.Code :=
  .bind 3 (.prim (.arr .set) [.var 0, .var 1, .var 2]) <|
  .ret (.var 3)

private def codeArrPushUniq : Own.Plain.Code :=
  .bind 3 (.prim (.arr .push) [.var 0, .var 2]) <|
  .ret (.var 3)

private def codeArrPopUniq : Own.Plain.Code :=
  .bind 3 (.prim (.arr .pop) [.var 0]) <|
  .ret (.var 3)

private def codeArrCopySliceUniq : Own.Plain.Code :=
  .bind 3 (.prim (.arr .copySlice) [.var 0, .lit (.nat 0), .var 1, .lit (.nat 0), .lit (.nat 4)]) <|
  .ret (.var 3)

#guard (checkInPlaceCode inPlaceSet0 .leaf ctxUniqArr codeArrSetUniq
  .leaf .leaf .leaf false false testCtors {}).isOk == true
#guard (checkInPlaceCode inPlaceSet0 .leaf ctxUniqArr codeArrPushUniq
  .leaf .leaf .leaf false false testCtors {}).isOk == true
#guard (checkInPlaceCode inPlaceSet0 .leaf ctxUniqArr codeArrPopUniq
  .leaf .leaf .leaf false false testCtors {}).isOk == true
#guard
  let Γ := DeepCtx.entryWith [0, 1] [true, false] [false, true] [false, true]
  (checkInPlaceCode inPlaceSet0 .leaf Γ codeArrCopySliceUniq
    .leaf .leaf .leaf false false testCtors {}).isOk == true

-- (IP-3) Positive: 0-arity constructor is immediate (no heap allocation), accepted
private def codeCtor0 : Own.Plain.Code :=
  .bind 1 (.ctor unitFirInfo []) <|
  .ret (.var 1)

#guard (checkInPlaceCode inPlaceSet0 .leaf (DeepCtx.entryWith [] [] [] []) codeCtor0
  .leaf .leaf .leaf false false testCtors {}).isOk == true

-- (IP-4) Negative: dynamic `reset` (`uniq = false`) rejected
private def codeDynReset : Own.Plain.Code :=
  .bind 1 (.proj 0 pairKey 0) <|
  .bind 2 (.proj 0 pairKey 1) <|
  .reset 0 0 pairFirInfo [some 1, some 2] false <|
  .reuse 3 0 pairFirInfo [.var 2, .var 1] false <|
  .ret (.var 3)

#guard (checkInPlaceCode inPlaceSet0 .leaf ctxUniqPair codeDynReset
  .leaf .leaf .leaf false false testCtors {}).isOk == false

-- (IP-5) Negative: dynamic `reuse` (`uniq = false`) rejected even after static `reset`
private def codeDynReuse : Own.Plain.Code :=
  .bind 1 (.proj 0 pairKey 0) <|
  .bind 2 (.proj 0 pairKey 1) <|
  .reset 0 0 pairFirInfo [some 1, some 2] true <|
  .reuse 3 0 pairFirInfo [.var 2, .var 1] false <|
  .ret (.var 3)

#guard (checkInPlaceCode inPlaceSet0 .leaf ctxUniqPair codeDynReuse
  .leaf .leaf .leaf false false testCtors {}).isOk == false

-- (IP-6) Negative: `.ensureUnique` rejected
private def codeEnsureUniq : Own.Plain.Code :=
  .ensureUnique 3 0 <|
  .ret (.var 3)

#guard (checkInPlaceCode inPlaceSet0 .leaf ctxSharedArr codeEnsureUniq
  .leaf .leaf .leaf false false testCtors {}).isOk == false

-- (IP-7) Negative: non-unique array `.set` (not `isUniq`) rejected
#guard (checkInPlaceCode inPlaceSet0 .leaf ctxSharedArr codeArrSetUniq
  .leaf .leaf .leaf false false testCtors {}).isOk == false

-- (IP-8) Negative: fresh non-0-arity `.ctor` allocation rejected
private def codeFreshCtor2 : Own.Plain.Code :=
  .bind 3 (.ctor pairFirInfo [.var 1, .var 2]) <|
  .ret (.var 3)

#guard (checkInPlaceCode inPlaceSet0 .leaf ctxUniqArr codeFreshCtor2
  .leaf .leaf .leaf false false testCtors {}).isOk == false

-- (IP-9) Negative: allocating array constructors (`replicate`, `extract`, `ofList`, `toList`, `append`) rejected
#guard (checkInPlaceCode inPlaceSet0 .leaf ctxUniqArr
  (.bind 3 (.prim (.arr .replicate) [.var 1, .var 2]) (.ret (.var 3)))
  .leaf .leaf .leaf false false testCtors {}).isOk == false
#guard (checkInPlaceCode inPlaceSet0 .leaf ctxUniqArr
  (.bind 3 (.prim (.arr .extract) [.var 0, .var 1, .var 2]) (.ret (.var 3)))
  .leaf .leaf .leaf false false testCtors {}).isOk == false
#guard (checkInPlaceCode inPlaceSet0 .leaf ctxUniqArr
  (.bind 3 (.prim (.arr .ofList) [.var 0]) (.ret (.var 3)))
  .leaf .leaf .leaf false false testCtors {}).isOk == false
#guard (checkInPlaceCode inPlaceSet0 .leaf ctxUniqArr
  (.bind 3 (.prim (.arr .toList) [.var 0]) (.ret (.var 3)))
  .leaf .leaf .leaf false false testCtors {}).isOk == false
#guard (checkInPlaceCode inPlaceSet0 .leaf ctxUniqArr
  (.bind 3 (.prim (.arr .append) [.var 0, .var 0]) (.ret (.var 3)))
  .leaf .leaf .leaf false false testCtors {}).isOk == false

-- (IP-10) Negative: call to non-`@[in_place]` callee rejected
private def codeCallOutside : Own.Plain.Code :=
  .bind 3 (.call 1 [.var 0]) <|
  .ret (.var 3)

#guard (checkInPlaceCode inPlaceSet0 .leaf ctxUniqArr codeCallOutside
  .leaf .leaf .leaf false false testCtors {}).isOk == false

-- (IP-11) Full `checkInPlaceLir`: positive pass, LIR fallback call rejection, immortal `none` rejection
private def ipFirBody : Fir.Code :=
  .bind 1 (.proj 0 pairKey 0) <|
  .bind 2 (.proj 0 pairKey 1) <|
  .bind 3 (.ctor pairFirInfo [.var 2, .var 1]) <|
  .ret (.var 3)

private def ipFirProg : Fir.Program :=
  { funs := Src.NatMap.insert .leaf 0
      { key := .const 1 [], params := [(0, .tobj)], body := ipFirBody, vars := 4, joins := 0 }
    size := 1
    exports := []
    ctors := testCtors
    known := {} }

private def ipOwnProg : Own.Plain.Program :=
  { source := ipFirProg
    bodies := Src.NatMap.insert .leaf 0 codeStaticResetReuse
    borrows := Src.NatMap.insert .leaf 0 [false]
    uniqs := Src.NatMap.insert .leaf 0 ([true], true) }

private def ipCleanLir : Lir.Program :=
  { funcs := #[
      { name := "f0", params := [0], results := 1, blocks := #[{ term := .ret [.v 0] }] },
      { name := "rt_is_unique", params := [0], results := 1, blocks := #[{ term := .ret [.imm 1] }] }
    ]
    main := 0 }

private def ipBadFallbackLir : Lir.Program :=
  { funcs := #[
      { name := "f0", params := [0], results := 1,
        blocks := #[{ body := #[.call [1] 1 [.v 0]], term := .ret [.v 1] }] },
      { name := "rt_is_unique", params := [0], results := 1, blocks := #[{ term := .ret [.imm 1] }] }
    ]
    main := 0 }

private def ipOwnCtx : InPlaceOwnCtx :=
  { fir := ipFirProg, own := ipOwnProg, forbiddenProcs := [1] }

-- Full `checkInPlaceLir` accepts clean static-unique reuse program
#guard (checkInPlaceLir 1 (some ipOwnCtx) inPlaceSet0 ipCleanLir 0 [0]).isOk == true

-- Full `checkInPlaceLir` rejects LIR call to forbidden `isUniqueProc` (id 1)
#guard (checkInPlaceLir 1 (some ipOwnCtx) inPlaceSet0 ipBadFallbackLir 0 [0, 1]).isOk == false

-- Full `checkInPlaceLir` fails closed on immortal/zero-RC route (`rcOwn? = none`)
#guard (checkInPlaceLir 1 none inPlaceSet0 ipCleanLir 0 [0]).isOk == false

/-! ## 3. `@[unboxed]` positive & fail-closed negative controls -/

-- (UB-1) `shapeUnboxed` boundary checks
#guard shapeUnboxed .irr == true
#guard shapeUnboxed (.word .w8) == true
#guard shapeUnboxed (.word .w16) == true
#guard shapeUnboxed (.word .w32) == true
#guard shapeUnboxed (.word .w64) == true
#guard shapeUnboxed (.natLt 256) == true
#guard shapeUnboxed (.natLt (2 ^ 64)) == true
#guard shapeUnboxed (.enum 7) == true
#guard shapeUnboxed (.arr (.word .w64) none) == true
#guard shapeUnboxed (.arr (.natLt 256) (some 32)) == true

#guard shapeUnboxed .nat == false
#guard shapeUnboxed (.natLt (2 ^ 64 + 1)) == false
#guard shapeUnboxed (.data 0) == false
#guard shapeUnboxed (.fn (.word .w64) (.word .w64)) == false
#guard shapeUnboxed (.inter (.word .w64) .nat) == false
#guard shapeUnboxed .any == false
#guard shapeUnboxed (.arr .nat none) == false
#guard shapeUnboxed (.arr .any (some 8)) == false
#guard shapeUnboxed (.arr (.data 0) none) == false

-- (UB-2) Real FIR + verified `ArrLayout` (`arrLayoutOk = true`) fixture:
-- `f0(a : Array UInt64, i : UInt64, x : UInt64) -> UInt64`:
--   v3 := a[i]
--   v4 := word .w64 .add v3 x
--   v5 := a.set i v4
--   v6 := v5[i]
--   ret v6
private def ubFirBody : Fir.Code :=
  .bind 3 (.prim (.arr .get) [.var 0, .var 1]) <|
  .bind 4 (.prim (.word .w64 .add) [.var 3, .var 2]) <|
  .bind 5 (.prim (.arr .set) [.var 0, .var 1, .var 4]) <|
  .bind 6 (.prim (.arr .get) [.var 5, .var 1]) <|
  .ret (.var 6)

private def ubFirProg : Fir.Program :=
  { funs := Src.NatMap.insert .leaf 0
      { key := .const 10 [], params := [(0, .tobj), (1, .tobj), (2, .tobj)],
        body := ubFirBody, vars := 7, joins := 0 }
    size := 1
    exports := []
    ctors := []
    known := {} }

private def ubFunShapes : Fir.Shape.FunShapes :=
  { params := [.arr (.word .w64) none, .word .w64, .word .w64]
    ret := .word .w64
    vars := Src.NatMap.ofList [
      (0, .arr (.word .w64) none),
      (1, .word .w64),
      (2, .word .w64),
      (3, .word .w64),
      (4, .word .w64),
      (5, .arr (.word .w64) none),
      (6, .word .w64)
    ] }

private def ubArrLayout : Cfg.Rc.Raw.ArrLayout :=
  { cert := { funs := Src.NatMap.insert .leaf 0 ubFunShapes }
    vars := Src.NatMap.insert .leaf 0 (Src.NatMap.ofList [
      (1, .w64), (2, .w64), (3, .w64), (4, .w64), (6, .w64)
    ])
    rets := Src.NatMap.insert .leaf 0 .w64 }

private def ubRcOwn : InPlaceOwnCtx :=
  { fir := ubFirProg
    own := { source := ubFirProg, bodies := .leaf } }

private def ubCleanLir : Lir.Program :=
  { funcs := #[
      { name := "f0", params := [0, 1, 2], results := 1,
        blocks := #[{ body := #[.assign 3 (.bin .add .w64 (.v 1) (.v 2))], term := .ret [.v 3] }] },
      { name := "rt_boxed_alloc", params := [0], results := 1,
        blocks := #[{ term := .ret [.imm 0] }] }
    ]
    main := 0 }

-- Verified `arrLayoutOk`, `funUnboxedFir`, and full `checkUnboxed` PASS!
#guard Cfg.Rc.Raw.arrLayoutOk ubFirProg ubArrLayout == true
#guard funUnboxedFir ubFirProg ubArrLayout 0 == true
#guard (checkUnboxed 1 (some ubArrLayout) (some ubRcOwn) [1] ubCleanLir 0 [0]).isOk == true

-- (UB-3) Negative: unbounded `.nat` return/var rejected by `funUnboxedFir`
private def ubBadNatLayout : Cfg.Rc.Raw.ArrLayout :=
  { ubArrLayout with
    cert := { funs := Src.NatMap.insert .leaf 0 { ubFunShapes with ret := .nat } }
    rets := .leaf }

#guard funUnboxedFir ubFirProg ubBadNatLayout 0 == false
#guard (checkUnboxed 1 (some ubBadNatLayout) (some ubRcOwn) [1] ubCleanLir 0 [0]).isOk == false

-- (UB-4) Negative: boxed `.arr .nat none` rejected by `funUnboxedFir`
private def ubBoxedArrShapes : Fir.Shape.FunShapes :=
  { ubFunShapes with
    params := [.arr .nat none, .word .w64, .word .w64]
    vars := Src.NatMap.ofList [
      (0, .arr .nat none), (1, .word .w64), (2, .word .w64),
      (3, .word .w64), (4, .word .w64), (5, .arr .nat none), (6, .word .w64)
    ] }

private def ubBoxedArrLayout : Cfg.Rc.Raw.ArrLayout :=
  { ubArrLayout with cert := { funs := Src.NatMap.insert .leaf 0 ubBoxedArrShapes } }

#guard funUnboxedFir ubFirProg ubBoxedArrLayout 0 == false

-- (UB-5) Negative: `tagged ↔ raw` boundary coercion (dropping raw width on local `v4` while keeping raw shape)
private def ubCoercedLayout : Cfg.Rc.Raw.ArrLayout :=
  { ubArrLayout with
    vars := Src.NatMap.insert .leaf 0 (Src.NatMap.ofList [
      (1, .w64), (2, .w64), (3, .w64), (6, .w64)
    ]) }

#guard funUnboxedFir ubFirProg ubCoercedLayout 0 == false
#guard unboxedNoCoercions ubFirProg ubCoercedLayout 0 .leaf ubFirBody == false

-- (UB-6) Negative: `.fail .natOverflow` in LIR rejected
private def ubOvfLir : Lir.Program :=
  { funcs := #[
      { name := "f0", params := [0, 1, 2], results := 1,
        blocks := #[
          { term := .br .eq .w64 (.v 1) (.imm 0) { target := 1 } { target := 2 } },
          { term := .ret [.v 2] },
          { term := .fail .natOverflow, cold := true }
        ] }
    ]
    main := 0 }

#guard funcHasBoxedOrTaggedFallback [1] ubOvfLir 0 == true
#guard (checkUnboxed 1 (some ubArrLayout) (some ubRcOwn) [1] ubOvfLir 0 [0]).isOk == false

-- (UB-7) Negative: call to boxed ctor/array allocator (id 1) in LIR rejected
private def ubBoxedCallLir : Lir.Program :=
  { funcs := #[
      { name := "f0", params := [0, 1, 2], results := 1,
        blocks := #[{ body := #[.call [3] 1 [.v 0]], term := .ret [.v 3] }] },
      { name := "rt_boxed_alloc", params := [0], results := 1,
        blocks := #[{ term := .ret [.imm 0] }] }
    ]
    main := 0 }

#guard funcHasBoxedOrTaggedFallback [1] ubBoxedCallLir 0 == true
#guard (checkUnboxed 1 (some ubArrLayout) (some ubRcOwn) [1] ubBoxedCallLir 0 [0, 1]).isOk == false

-- (UB-8) Negative: missing `arrLayout? = none` or `rcOwn? = none` fails closed
#guard (checkUnboxed 1 none (some ubRcOwn) [1] ubCleanLir 0 [0]).isOk == false
#guard (checkUnboxed 1 (some ubArrLayout) none [1] ubCleanLir 0 [0]).isOk == false

-- (UB-9) Regression: `scalarPrimUnboxed` rejects tagged-only Nat prims (`natGcd`, `natPow`, `natShl`),
-- unsupported `.word` comparison ops, and tagged destinations for raw Nat/word prims
#guard scalarPrimUnboxed ubArrLayout 0 4 .natGcd [.var 1, .var 2] == false
#guard scalarPrimUnboxed ubArrLayout 0 4 .natPow [.var 1, .var 2] == false
#guard scalarPrimUnboxed ubArrLayout 0 4 .natShl [.var 1, .var 2] == false
#guard scalarPrimUnboxed ubArrLayout 0 4 (.word .w64 .decEq) [.var 1, .var 2] == false
#guard scalarPrimUnboxed ubArrLayout 0 4 (.word .w32 .mulWideHi) [.var 1, .var 2] == false
#guard scalarPrimUnboxed ubArrLayout 0 0 .natAdd [.var 1, .var 2] == false
#guard scalarPrimUnboxed ubArrLayout 0 0 (.word .w64 .add) [.var 1, .var 2] == false
#guard scalarPrimUnboxed ubArrLayout 0 4 .natAdd [.var 1, .var 2] == true
#guard scalarPrimUnboxed ubArrLayout 0 4 (.word .w64 .mulWideHi) [.var 1, .var 2] == true
#guard scalarPrimUnboxed ubArrLayout 0 0 .natBlt [.var 1, .var 2] == true
#guard scalarPrimUnboxed ubArrLayout 0 0 .natBeq [.var 1, .lit (.nat 42)] == true
#guard scalarPrimUnboxed ubArrLayout 0 4 .natBlt [.var 1, .var 2] == false

private def ubNatGcdBody : Fir.Code :=
  .bind 4 (.prim .natGcd [.var 1, .var 2]) <|
  .ret (.var 4)

private def ubNatPowBody : Fir.Code :=
  .bind 4 (.prim .natPow [.var 1, .var 2]) <|
  .ret (.var 4)

private def ubNatShlBody : Fir.Code :=
  .bind 4 (.prim .natShl [.var 1, .var 2]) <|
  .ret (.var 4)

#guard unboxedNoCoercions ubFirProg ubArrLayout 0 .leaf ubNatGcdBody == false
#guard unboxedNoCoercions ubFirProg ubArrLayout 0 .leaf ubNatPowBody == false
#guard unboxedNoCoercions ubFirProg ubArrLayout 0 .leaf ubNatShlBody == false

private def ubNatGcdProg : Fir.Program :=
  { ubFirProg with
    funs := Src.NatMap.insert .leaf 0
      { key := .const 10 [], params := [(0, .tobj), (1, .tobj), (2, .tobj)],
        body := ubNatGcdBody, vars := 7, joins := 0 } }

private def ubNatPowProg : Fir.Program :=
  { ubFirProg with
    funs := Src.NatMap.insert .leaf 0
      { key := .const 10 [], params := [(0, .tobj), (1, .tobj), (2, .tobj)],
        body := ubNatPowBody, vars := 7, joins := 0 } }

#guard funUnboxedFir ubNatGcdProg ubArrLayout 0 == false
#guard funUnboxedFir ubNatPowProg ubArrLayout 0 == false

/-! ## 4. Array-route `arrReuseBase` runtime procedure coverage (`InPlace`, `UnboxedCheck`, `DefAsserts`) -/

private def testReuseLayout : Cfg.Rc.Native.Layout :=
  { sourceCount := 1, ctors := [pairLamInfo, unitLamInfo] }

-- `boxedOrTaggedProcs` on the array route bans all 5 constructor reuse procs (`arrReuseBase`)
#guard (boxedOrTaggedProcs testReuseLayout).contains
  (Cfg.Rc.ArrayNative.arrIsUniqueProc testReuseLayout) == true
#guard (boxedOrTaggedProcs testReuseLayout).contains
  (Cfg.Rc.ArrayNative.arrResetWrapper testReuseLayout 0) == true
#guard (boxedOrTaggedProcs testReuseLayout).contains
  (Cfg.Rc.ArrayNative.arrResetUWrapper testReuseLayout 0) == true
#guard (boxedOrTaggedProcs testReuseLayout).contains
  (Cfg.Rc.ArrayNative.arrReuseWrapper testReuseLayout 0) == true
#guard (boxedOrTaggedProcs testReuseLayout).contains
  (Cfg.Rc.ArrayNative.arrReuseUWrapper testReuseLayout 0) == true

-- Direct `checkUnboxed` negative control: calling `arrReuseUWrapper` in LIR is rejected
private def ubArrReuseUId : Lir.FunId := Cfg.Rc.ArrayNative.arrReuseUWrapper testReuseLayout 0

private def ubArrReuseCallLir : Lir.Program :=
  let stub : Lir.Func :=
    { name := "stub", params := [0], results := 1, blocks := #[{ term := .ret [.v 0] }] }
  let funcs := Array.replicate (ubArrReuseUId + 1) stub
  let f0 : Lir.Func :=
    { name := "f0", params := [0, 1, 2], results := 1,
      blocks := #[{ body := #[.call [3] ubArrReuseUId [.v 0]], term := .ret [.v 3] }] }
  { funcs := funcs.set! 0 f0, main := 0 }

#guard funcHasBoxedOrTaggedFallback (boxedOrTaggedProcs testReuseLayout)
  ubArrReuseCallLir 0 == true
#guard (checkUnboxed 1 (some ubArrLayout) (some ubRcOwn)
  (boxedOrTaggedProcs testReuseLayout) ubArrReuseCallLir 0 [0, ubArrReuseUId]).isOk == false

-- `inPlaceForbiddenProcs` on the array route bans dynamic `arrIsUniqueProc`/`arrResetWrapper`/`arrReuseWrapper`
-- without falsely flagging `ops.classFor` (`testReuseLayout.isUniqueProc`) or static `arrResetU`/`arrReuseU`
#guard (inPlaceForbiddenProcs testReuseLayout).contains
  (Cfg.Rc.ArrayNative.arrIsUniqueProc testReuseLayout) == true
#guard (inPlaceForbiddenProcs testReuseLayout).contains
  (Cfg.Rc.ArrayNative.arrResetWrapper testReuseLayout 0) == true
#guard (inPlaceForbiddenProcs testReuseLayout).contains
  (Cfg.Rc.ArrayNative.arrReuseWrapper testReuseLayout 0) == true
#guard (inPlaceForbiddenProcs testReuseLayout).contains
  (Cfg.Rc.ArrayNative.arrResetUWrapper testReuseLayout 0) == false
#guard (inPlaceForbiddenProcs testReuseLayout).contains
  (Cfg.Rc.ArrayNative.arrReuseUWrapper testReuseLayout 0) == false
#guard (inPlaceForbiddenProcs testReuseLayout).contains
  (Cfg.Rc.ArrayNative.opsFns testReuseLayout).classFor == false

-- `DefAsserts.arrayRcProcIds` includes `arrReuseProcs` in `rcProcs` and `arrReuse(U)Wrapper` in `allocProcs`
private def testArrRcPair : List Lir.FunId × List Lir.FunId :=
  Recheck.DefAsserts.arrayRcProcIds testReuseLayout testReuseLayout.decProc

#guard testArrRcPair.1.contains (Cfg.Rc.ArrayNative.arrIsUniqueProc testReuseLayout) == true
#guard testArrRcPair.1.contains (Cfg.Rc.ArrayNative.arrResetWrapper testReuseLayout 0) == true
#guard testArrRcPair.1.contains (Cfg.Rc.ArrayNative.arrResetUWrapper testReuseLayout 0) == true
#guard testArrRcPair.1.contains (Cfg.Rc.ArrayNative.arrReuseWrapper testReuseLayout 0) == true
#guard testArrRcPair.1.contains (Cfg.Rc.ArrayNative.arrReuseUWrapper testReuseLayout 0) == true
#guard testArrRcPair.2.contains (Cfg.Rc.ArrayNative.arrReuseWrapper testReuseLayout 0) == true
#guard testArrRcPair.2.contains (Cfg.Rc.ArrayNative.arrReuseUWrapper testReuseLayout 0) == true
#guard testArrRcPair.2.contains (Cfg.Rc.ArrayNative.arrIsUniqueProc testReuseLayout) == false

/-! ## Array-free programs: the ids and the inlined code of `ArrayPublic.lower`

Every plain-RC program is lowered by `ArrayPublic.lower`, so an array-free program's constructor
reuse procedures sit at `arrReuseBase` like an array program's. `swapPair` takes a shared `Pair`
(the caller reads it again), so its body counts the fields and allocates a fresh cell; the
lowering inlines both, and the `@[no_rc]` and `@[no_alloc]` checks refuse the inlined code with
no help from the Cfg tables. -/

private def afFalse : Key.CtorKey := .src 1990
private def afTrue : Key.CtorKey := .src 1991
private def afPair : Key.CtorKey := .src 1992
private def afPairInfo : Fir.CtorInfo :=
  { key := afPair, tag := 0, nobj := 2, nscalar := 0, fieldKinds := [.shared, .shared] }

private def swapPair : Fir.Fun :=
  { key := .const 1200 [], params := [(0, .tobj)], vars := 4, joins := 0
    body := .case 0 [.mk afPair (.bind 1 (.proj 0 afPair 0) <| .bind 2 (.proj 0 afPair 1) <|
      .bind 3 (.ctor afPairInfo [.var 2, .var 1]) (.ret (.var 3)))] none }

private def swapMain : Fir.Fun :=
  { key := .const 1201 [], params := [(0, .tobj)], vars := 8, joins := 0
    body := .bind 1 (.prim .natAdd [.var 0, .lit (.nat 1)]) <|
      .bind 2 (.ctor afPairInfo [.var 0, .var 1]) <| .bind 3 (.call 0 [.var 2]) <|
      .bind 4 (.proj 3 afPair 0) <| .bind 5 (.proj 2 afPair 0) <|
      .bind 6 (.prim .natAdd [.var 4, .var 5]) (.ret (.var 6)) }

private def swapProg : Fir.Program :=
  { funs := Src.NatMap.ofDense [swapPair, swapMain], size := 2, exports := [1]
    ctors := [{ key := afFalse, tag := 0, arity := 0 }, { key := afTrue, tag := 1, arity := 0 },
              { key := afPair, tag := 0, arity := 2 }]
    known := { boolFalse := some afFalse, boolTrue := some afTrue } }

private def swapLowered : Option (Cfg.Rc.Program × Cfg.Rc.Public.Lowered) := do
  let (bodies, borrows, uniqs) := Live.liveMapFull swapProg
  let P ← Cfg.Rc.generate swapProg bodies
  guard (Cfg.Rc.checkScopedProgram swapProg bodies P borrows uniqs)
  match Cfg.Rc.ArrayPublic.lower {} swapProg bodies P borrows uniqs with
  | .ok l => some (P, l)
  | .error _ => none

private def swapLayout : Cfg.Rc.Native.Layout :=
  match swapLowered with
  | some (P, _) => ⟨P.base.size, P.base.ctors.filter (fun c => c.arity > 0)⟩
  | none => ⟨0, []⟩

#guard swapProg.hasArrPrim == false
#guard swapLowered.isSome

-- The forbidden and boxed id sets of the array-free program name its reuse procedures.
#guard (inPlaceForbiddenProcs swapLayout).contains
  (Cfg.Rc.ArrayNative.arrIsUniqueProc swapLayout)
#guard (inPlaceForbiddenProcs swapLayout).contains
  (Cfg.Rc.ArrayNative.arrResetWrapper swapLayout 0)
#guard (boxedOrTaggedProcs swapLayout).contains
  (Cfg.Rc.ArrayNative.arrReuseWrapper swapLayout 0)
#guard ((Recheck.DefAsserts.arrayRcProcIds swapLayout 0).1).contains
  (Cfg.Rc.ArrayNative.arrResetWrapper swapLayout 0)

-- The inlined counting and allocation of `swapPair` (function 0) are refused on the LIR alone.
private def swapNoCfg (P : Cfg.Rc.Program) : Cfg.Program := { P.base with funs := Src.NatMap.leaf }

#guard match swapLowered with
  | some (P, l) =>
    let lp := l.runtime.program
    let (rc, alloc) := Recheck.DefAsserts.arrayRcProcIds swapLayout l.drop
    match Recheck.DefAsserts.computeReach lp 0 with
    | some reach =>
      !Recheck.DefAsserts.checkNoRc (swapNoCfg P) none rc lp 0 reach &&
      Recheck.DefAsserts.funcHasAlloc (swapNoCfg P) alloc lp 0
    | none => false
  | none => false

end IxCCTests.Recheck.PerfContractTests
