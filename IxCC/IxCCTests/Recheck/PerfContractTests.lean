import IxCC.Own.Plain.Proof.InPlace
import IxCC.Recheck.Proof.UnboxedCheck
import IxCC.Recheck.DefAsserts
import IxCC.Cfg.Rc.ArrayPublic
import IxCC.Own.Plain.Live
import IxCCTests.GuardRunner

/-!
# Wave-4 Performance Contract Tests (`@[in_place]`, `@[unboxed]`, and the raw gate)

Verifies:
1. Standard-axiom fences (`#guard_msgs in #print axioms`) on
   `checkInPlace_sound`, `checkInPlaceCode_safe`, `checkInPlace_rejects_none_rcOwn`,
   `checkUnboxed_sound`, `funUnboxedFir_spec`, `funcHasNatOverflow_false_spec` and
   `scalarPrimUnboxed_rejects_tagged_prims`.
2. Positive and fail-closed negative `#guard` suites for `@[in_place]`:
   - accepts static unique `reset`/`reuse` (`uniq = true`) and `isUniq` array
     `set`/`pop`/`copySlice` + 0-arity `ctor`,
   - rejects array `push` (growth: it may reallocate), at the Own level and as a raw-program
     call to a push procedure (refused by name), dynamic `reset`/`reuse` (`uniq = false`),
     `ensureUnique`, non-unique array `set`, allocating array constructors (`replicate`,
     `extract`, `ofList`, `toList`, `append`), fresh non-0-arity `ctor` alloc,
     non-`@[in_place]` callee, a raw-program call to `isUnique` (refused by name), and
     immortal `rcOwn? = none`.
3. Positive and fail-closed negative `#guard` suites for `@[unboxed]`:
   - `shapeUnboxed` admits `.irr`/`.word`/bounded `.natLt`/`.enum`/packed `.arr`
     and rejects `.nat`/over-64-bit `.natLt`/`.data`/`.fn`/`.inter`/`.any`/boxed `.arr`,
   - `scalarPrimUnboxed` whitelists only raw-lowered `isNatRaw64`, supported
     `.word`, and raw comparison prims, rejecting `.natGcd`, `.natPow`,
     `.natShl`, unsupported `.word` ops, and tagged destinations,
   - accepts raw `.w64` / `.w32` / bounded `natLt` loop + packed array fixture
     passing real `arrLayoutOk` + `funUnboxedFir` + `checkUnboxed`,
   - admits a `.nat` local held in a raw 64-bit register, and rejects a tagged `.nat`, a
     `.nat` result, a raw `.nat` stored into a constructor or passed to a tagged parameter,
     unbounded `.nat` shapes, boxed `.arr`, `tagged ↔ raw` boundary coercion,
     `.fail .natOverflow`, raw-program calls to the boxed array allocator and to
     `arrReuseUWrapper`, and missing `arrLayout? = none` or `rcOwn? = none`,
   - admits the shared array size procedures: a packed array's size is accepted, a boxed
     array's is refused by the array layout, naming the function.
4. The admitted ids of the raw gate (`Cfg.Rc.RawGate.allow`) on the constructor reuse procedures
   at `Cfg.Rc.ArrayNative.arrReuseBase`.
5. The array-free `Pair` swap: refused by `@[no_rc]` and `@[no_alloc]` on its raw program, by
   name, when the caller reads the pair again; accepted by `@[no_rc]` when the pair is unique.
6. Tagged `Nat` addition: its raw program keeps a `natOverflow` exit and `@[unboxed]` refuses it
   there, naming the function.
-/


set_option compiler.extract_closed false

namespace IxCCTests.Recheck.PerfContractTests

open IxCC
open IxCC.Own.Plain
open IxCC.Own.Plain.InPlace
open IxCC.Recheck.UnboxedCheck

/-! ## 1. Standard-axiom fences -/

/-- info: 'IxCC.Own.Plain.InPlace.checkInPlace_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Own.Plain.InPlace.checkInPlace_sound

/-- info: 'IxCC.Own.Plain.InPlace.checkInPlaceCode_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Own.Plain.InPlace.checkInPlaceCode_safe

/-- info: 'IxCC.Own.Plain.InPlace.checkInPlace_rejects_none_rcOwn' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms IxCC.Own.Plain.InPlace.checkInPlace_rejects_none_rcOwn

/-- info: 'IxCC.Recheck.UnboxedCheck.checkUnboxed_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Recheck.UnboxedCheck.checkUnboxed_sound

/-- info: 'IxCC.Recheck.UnboxedCheck.funUnboxedFir_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Recheck.UnboxedCheck.funUnboxedFir_spec

/-- info: 'IxCC.Recheck.UnboxedCheck.funcHasNatOverflow_false_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Recheck.UnboxedCheck.funcHasNatOverflow_false_spec

/-- info: 'IxCC.Recheck.UnboxedCheck.scalarPrimUnboxed_rejects_tagged_prims' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms IxCC.Recheck.UnboxedCheck.scalarPrimUnboxed_rejects_tagged_prims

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

private def _guard_1 (_ : Unit) : Bool :=
  (checkInPlaceCode inPlaceSet0 .leaf ctxUniqPair codeStaticResetReuse
    .leaf .leaf .leaf false false testCtors {}).isOk == true

-- (IP-2) Statically unique `isUniq` array `.set`, `.pop`, `.copySlice` accepted; `.push` refused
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

private def _guard_2 (_ : Unit) : Bool :=
  (checkInPlaceCode inPlaceSet0 .leaf ctxUniqArr codeArrSetUniq
    .leaf .leaf .leaf false false testCtors {}).isOk == true
-- `.push` is refused even on a statically unique array (growth may reallocate).
private def _guard_3 (_ : Unit) : Bool :=
  match checkInPlaceCode inPlaceSet0 .leaf ctxUniqArr codeArrPushUniq
    .leaf .leaf .leaf false false testCtors {} with
  | .error e => e == "in_place: growth: array push may reallocate"
  | .ok _ => false
private def _guard_4 (_ : Unit) : Bool :=
  (checkInPlaceCode inPlaceSet0 .leaf ctxUniqArr codeArrPopUniq
    .leaf .leaf .leaf false false testCtors {}).isOk == true
private def _guard_5 (_ : Unit) : Bool :=
  let Γ := DeepCtx.entryWith [0, 1] [true, false] [false, true] [false, true]
  (checkInPlaceCode inPlaceSet0 .leaf Γ codeArrCopySliceUniq
    .leaf .leaf .leaf false false testCtors {}).isOk == true

-- (IP-3) Positive: 0-arity constructor is immediate (no heap allocation), accepted
private def codeCtor0 : Own.Plain.Code :=
  .bind 1 (.ctor unitFirInfo []) <|
  .ret (.var 1)

private def _guard_6 (_ : Unit) : Bool :=
  (checkInPlaceCode inPlaceSet0 .leaf (DeepCtx.entryWith [] [] [] []) codeCtor0
    .leaf .leaf .leaf false false testCtors {}).isOk == true

-- (IP-4) Negative: dynamic `reset` (`uniq = false`) rejected
private def codeDynReset : Own.Plain.Code :=
  .bind 1 (.proj 0 pairKey 0) <|
  .bind 2 (.proj 0 pairKey 1) <|
  .reset 0 0 pairFirInfo [some 1, some 2] false <|
  .reuse 3 0 pairFirInfo [.var 2, .var 1] false <|
  .ret (.var 3)

private def _guard_7 (_ : Unit) : Bool :=
  (checkInPlaceCode inPlaceSet0 .leaf ctxUniqPair codeDynReset
    .leaf .leaf .leaf false false testCtors {}).isOk == false

-- (IP-5) Negative: dynamic `reuse` (`uniq = false`) rejected even after static `reset`
private def codeDynReuse : Own.Plain.Code :=
  .bind 1 (.proj 0 pairKey 0) <|
  .bind 2 (.proj 0 pairKey 1) <|
  .reset 0 0 pairFirInfo [some 1, some 2] true <|
  .reuse 3 0 pairFirInfo [.var 2, .var 1] false <|
  .ret (.var 3)

private def _guard_8 (_ : Unit) : Bool :=
  (checkInPlaceCode inPlaceSet0 .leaf ctxUniqPair codeDynReuse
    .leaf .leaf .leaf false false testCtors {}).isOk == false

-- (IP-6) Negative: `.ensureUnique` rejected
private def codeEnsureUniq : Own.Plain.Code :=
  .ensureUnique 3 0 <|
  .ret (.var 3)

private def _guard_9 (_ : Unit) : Bool :=
  (checkInPlaceCode inPlaceSet0 .leaf ctxSharedArr codeEnsureUniq
    .leaf .leaf .leaf false false testCtors {}).isOk == false

-- (IP-7) Negative: non-unique array `.set` (not `isUniq`) rejected
private def _guard_10 (_ : Unit) : Bool :=
  (checkInPlaceCode inPlaceSet0 .leaf ctxSharedArr codeArrSetUniq
    .leaf .leaf .leaf false false testCtors {}).isOk == false

-- (IP-8) Negative: fresh non-0-arity `.ctor` allocation rejected
private def codeFreshCtor2 : Own.Plain.Code :=
  .bind 3 (.ctor pairFirInfo [.var 1, .var 2]) <|
  .ret (.var 3)

private def _guard_11 (_ : Unit) : Bool :=
  (checkInPlaceCode inPlaceSet0 .leaf ctxUniqArr codeFreshCtor2
    .leaf .leaf .leaf false false testCtors {}).isOk == false

-- (IP-9) Negative: allocating array constructors (`replicate`, `extract`, `ofList`, `toList`, `append`) rejected
private def _guard_12 (_ : Unit) : Bool :=
  (checkInPlaceCode inPlaceSet0 .leaf ctxUniqArr
    (.bind 3 (.prim (.arr .replicate) [.var 1, .var 2]) (.ret (.var 3)))
    .leaf .leaf .leaf false false testCtors {}).isOk == false
private def _guard_13 (_ : Unit) : Bool :=
  (checkInPlaceCode inPlaceSet0 .leaf ctxUniqArr
    (.bind 3 (.prim (.arr .extract) [.var 0, .var 1, .var 2]) (.ret (.var 3)))
    .leaf .leaf .leaf false false testCtors {}).isOk == false
private def _guard_14 (_ : Unit) : Bool :=
  (checkInPlaceCode inPlaceSet0 .leaf ctxUniqArr
    (.bind 3 (.prim (.arr .ofList) [.var 0]) (.ret (.var 3)))
    .leaf .leaf .leaf false false testCtors {}).isOk == false
private def _guard_15 (_ : Unit) : Bool :=
  (checkInPlaceCode inPlaceSet0 .leaf ctxUniqArr
    (.bind 3 (.prim (.arr .toList) [.var 0]) (.ret (.var 3)))
    .leaf .leaf .leaf false false testCtors {}).isOk == false
private def _guard_16 (_ : Unit) : Bool :=
  (checkInPlaceCode inPlaceSet0 .leaf ctxUniqArr
    (.bind 3 (.prim (.arr .append) [.var 0, .var 0]) (.ret (.var 3)))
    .leaf .leaf .leaf false false testCtors {}).isOk == false

-- (IP-10) Negative: call to non-`@[in_place]` callee rejected
private def codeCallOutside : Own.Plain.Code :=
  .bind 3 (.call 1 [.var 0]) <|
  .ret (.var 3)

private def _guard_17 (_ : Unit) : Bool :=
  (checkInPlaceCode inPlaceSet0 .leaf ctxUniqArr codeCallOutside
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

/-- Whether `t` occurs in `s`. -/
private def hasSub (s t : String) : Bool := (s.splitOn t).length > 1

private def stubFn : Lir.Func :=
  { name := "stub", params := [0], results := 1, blocks := #[{ term := .ret [.v 0] }] }

/-- A program whose function 0 calls `g`; every other function is a stub. -/
private def callerOf (g : Lir.FunId) : Lir.Program :=
  let f0 : Lir.Func :=
    { name := "f0", params := [0, 1, 2], results := 1,
      blocks := #[{ body := #[.call [3] g [.v 0]], term := .ret [.v 3] }] }
  { funcs := (Array.replicate (g + 1) stubFn).set! 0 f0, main := 0 }

private def ipLayout : Cfg.Rc.Native.Layout := { sourceCount := 1, ctors := [] }

private def ipCleanLir : Lir.Program := { funcs := #[stubFn], main := 0 }

-- Two calls to 1, a tail call from 1 to 3, and a tail call from 0 to 2.
-- Function 4 is present and forbidden but unreachable.
private def rawCalls : Lir.Program :=
  let f0 := { stubFn with blocks := #[{
    body := #[.call [1] 1 [.v 0], .call [2] 1 [.v 1]], term := .tail 2 [.v 2] }] }
  let f1 := { stubFn with blocks := #[{ term := .tail 3 [.v 0] }] }
  { funcs := #[f0, f1, stubFn, stubFn, stubFn], main := 0 }

private def rawRefusal (allowed : List Lir.FunId) (p : Lir.Program) : Option String :=
  match Recheck.DefAsserts.checkRawWith "@[no_rc]" ipLayout allowed p 0 with
  | .ok () => none
  | .error msg => some msg

private def firstRefusal : String :=
  "function 0: @[no_rc] refused: it reaches runtime procedure 2 " ++
  "(the count release wrapper), which @[no_rc] does not admit"

private def ipIsUnique : Lir.FunId := Cfg.Rc.ArrayNative.arrIsUniqueProc ipLayout

private def ipOwnCtx : InPlaceOwnCtx :=
  { fir := ipFirProg, own := ipOwnProg, layout := ipLayout }

-- Full `checkInPlaceLir` accepts clean static-unique reuse program
private def _guard_18 (_ : Unit) : Bool :=
  (checkInPlaceLir 1 (some ipOwnCtx) inPlaceSet0 ipCleanLir 0 [0]).isOk == true

-- Full `checkInPlaceLir` accepts a call to a count procedure (`incWrapper`)
private def _guard_19 (_ : Unit) : Bool :=
  (checkInPlaceLir 1 (some ipOwnCtx) inPlaceSet0 (callerOf ipLayout.incWrapper) 0
    [0, ipLayout.incWrapper]).isOk == true

-- Full `checkInPlaceLir` refuses a raw-program call to `isUnique`, by id and role
private def _guard_20 (_ : Unit) : Bool :=
  match checkInPlaceLir 1 (some ipOwnCtx) inPlaceSet0 (callerOf ipIsUnique) 0
      [0, ipIsUnique] with
    | .error m => hasSub m s!"function {ipIsUnique} (the uniqueness test (isUnique))"
    | .ok () => false

-- Full `checkInPlaceLir` refuses a raw-program call to a packed unique push as growth, by id
private def ipPushUniq : Lir.FunId := Cfg.Rc.ArrayNative.pushUniqWrapId ipLayout .w64

private def _guard_21 (_ : Unit) : Bool :=
  match checkInPlaceLir 1 (some ipOwnCtx) inPlaceSet0 (callerOf ipPushUniq) 0
      [0, ipPushUniq] with
    | .error m => hasSub m "in_place: growth" && hasSub m s!"function {ipPushUniq} ("
    | .ok () => false

-- Full `checkInPlaceLir` fails closed on immortal/zero-RC route (`rcOwn? = none`)
private def _guard_22 (_ : Unit) : Bool :=
  (checkInPlaceLir 1 none inPlaceSet0 ipCleanLir 0 [0]).isOk == false

/-! ## 3. `@[unboxed]` positive & fail-closed negative controls -/

-- (UB-1) `shapeUnboxed` boundary checks
private def _guard_23 (_ : Unit) : Bool :=
  shapeUnboxed .irr == true
private def _guard_24 (_ : Unit) : Bool :=
  shapeUnboxed (.word .w8) == true
private def _guard_25 (_ : Unit) : Bool :=
  shapeUnboxed (.word .w16) == true
private def _guard_26 (_ : Unit) : Bool :=
  shapeUnboxed (.word .w32) == true
private def _guard_27 (_ : Unit) : Bool :=
  shapeUnboxed (.word .w64) == true
private def _guard_28 (_ : Unit) : Bool :=
  shapeUnboxed (.natLt 256) == true
private def _guard_29 (_ : Unit) : Bool :=
  shapeUnboxed (.natLt (2 ^ 64)) == true
private def _guard_30 (_ : Unit) : Bool :=
  shapeUnboxed (.enum 7) == true
private def _guard_31 (_ : Unit) : Bool :=
  shapeUnboxed (.arr (.word .w64) none) == true
private def _guard_32 (_ : Unit) : Bool :=
  shapeUnboxed (.arr (.natLt 256) (some 32)) == true

private def _guard_33 (_ : Unit) : Bool :=
  shapeUnboxed .nat == false
private def _guard_34 (_ : Unit) : Bool :=
  shapeUnboxed (.natLt (2 ^ 64 + 1)) == false
private def _guard_35 (_ : Unit) : Bool :=
  shapeUnboxed (.data 0) == false
private def _guard_36 (_ : Unit) : Bool :=
  shapeUnboxed (.fn (.word .w64) (.word .w64)) == false
private def _guard_37 (_ : Unit) : Bool :=
  shapeUnboxed (.inter (.word .w64) .nat) == false
private def _guard_38 (_ : Unit) : Bool :=
  shapeUnboxed .any == false
private def _guard_39 (_ : Unit) : Bool :=
  shapeUnboxed (.arr .nat none) == false
private def _guard_40 (_ : Unit) : Bool :=
  shapeUnboxed (.arr .any (some 8)) == false
private def _guard_41 (_ : Unit) : Bool :=
  shapeUnboxed (.arr (.data 0) none) == false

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
    own := { source := ubFirProg, bodies := .leaf }
    layout := ipLayout }

private def ubCleanLir : Lir.Program := { funcs := #[stubFn], main := 0 }

-- Verified `arrLayoutOk`, `funUnboxedFir`, and full `checkUnboxed` PASS!
private def _guard_42 (_ : Unit) : Bool :=
  Cfg.Rc.Raw.arrLayoutOk ubFirProg ubArrLayout == true
private def _guard_43 (_ : Unit) : Bool :=
  funUnboxedFir ubFirProg ubArrLayout 0 == true
private def _guard_44 (_ : Unit) : Bool :=
  (checkUnboxed 1 (some ubArrLayout) (some ubRcOwn) ubCleanLir 0 [0]).isOk == true

-- (UB-3) Negative: unbounded `.nat` return/var rejected by `funUnboxedFir`
private def ubBadNatLayout : Cfg.Rc.Raw.ArrLayout :=
  { ubArrLayout with
    cert := { funs := Src.NatMap.insert .leaf 0 { ubFunShapes with ret := .nat } }
    rets := .leaf }

private def _guard_45 (_ : Unit) : Bool :=
  funUnboxedFir ubFirProg ubBadNatLayout 0 == false
private def _guard_46 (_ : Unit) : Bool :=
  (checkUnboxed 1 (some ubBadNatLayout) (some ubRcOwn) ubCleanLir 0 [0]).isOk == false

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

private def _guard_47 (_ : Unit) : Bool :=
  funUnboxedFir ubFirProg ubBoxedArrLayout 0 == false

-- (UB-5) Negative: `tagged ↔ raw` boundary coercion (dropping raw width on local `v4` while keeping raw shape)
private def ubCoercedLayout : Cfg.Rc.Raw.ArrLayout :=
  { ubArrLayout with
    vars := Src.NatMap.insert .leaf 0 (Src.NatMap.ofList [
      (1, .w64), (2, .w64), (3, .w64), (6, .w64)
    ]) }

private def _guard_48 (_ : Unit) : Bool :=
  funUnboxedFir ubFirProg ubCoercedLayout 0 == false
private def _guard_49 (_ : Unit) : Bool :=
  unboxedNoCoercions ubFirProg ubCoercedLayout 0 .leaf ubFirBody == false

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

private def _guard_50 (_ : Unit) : Bool :=
  funcHasNatOverflow ubOvfLir 0 == true
private def _guard_51 (_ : Unit) : Bool :=
  (checkUnboxed 1 (some ubArrLayout) (some ubRcOwn) ubOvfLir 0 [0]).isOk == false

-- (UB-N) A `.nat` variable (an array length or index) held in a raw 64-bit register is admitted;
-- every way such a `Nat` could leave 64 bits or be boxed/tagged stays refused.
private def ubNatShapes : Fir.Shape.FunShapes :=
  { ubFunShapes with vars := ubFunShapes.vars.insert 1 .nat }

private def ubNatLayout : Cfg.Rc.Raw.ArrLayout :=
  { ubArrLayout with cert := { funs := Src.NatMap.insert .leaf 0 ubNatShapes } }

-- admitted: raw 64-bit `.nat` local
private def _guard_52 (_ : Unit) : Bool :=
  varUnboxed ubNatLayout ubNatShapes 0 1 == true
-- refused: the same `.nat` left tagged by the layout
private def ubNatTaggedLayout : Cfg.Rc.Raw.ArrLayout :=
  { ubNatLayout with
    vars := Src.NatMap.insert .leaf 0 (Src.NatMap.ofList [(2, .w64), (3, .w64), (4, .w64), (6, .w64)]) }
private def _guard_53 (_ : Unit) : Bool :=
  varUnboxed ubNatTaggedLayout ubNatShapes 0 1 == false
-- refused: a raw `.nat` with a reachable checked-arithmetic overflow exit
private def _guard_54 (_ : Unit) : Bool :=
  (checkUnboxed 1 (some ubNatLayout) (some ubRcOwn) ubOvfLir 0 [0]).isOk == false
-- refused: a function returning a `.nat`, even with a raw 64-bit result width
private def ubNatRetLayout : Cfg.Rc.Raw.ArrLayout :=
  { ubArrLayout with
    cert := { funs := Src.NatMap.insert .leaf 0 { ubNatShapes with ret := .nat } } }
private def _guard_55 (_ : Unit) : Bool :=
  funUnboxedFir ubFirProg ubNatRetLayout 0 == false
-- refused: a raw `.nat` stored into a constructor
private def _guard_56 (_ : Unit) : Bool :=
  unboxedNoCoercions ubFirProg ubNatLayout 0 .leaf
    (.bind 3 (.ctor pairFirInfo [.var 1, .var 2]) (.ret (.var 3))) == false
-- refused: a raw `.nat` passed to a callee that takes it tagged (callee 1's parameter 0 has no
-- raw width)
private def _guard_57 (_ : Unit) : Bool :=
  argsMatchParams ubNatLayout 0 1 [.var 1] [0] == false

-- (UB-7) Negative: a raw-program call to the boxed array allocator is refused by id and role
private def ubBoxedAlloc : Lir.FunId := Cfg.Rc.ArrayNative.arrBase ipLayout + 2

private def _guard_58 (_ : Unit) : Bool :=
  match checkUnboxed 1 (some ubArrLayout) (some ubRcOwn) (callerOf ubBoxedAlloc) 0
      [0, ubBoxedAlloc] with
    | .error m => hasSub m s!"function {ubBoxedAlloc} (the boxed array allocator)"
    | .ok () => false

-- (UB-10) The array size read: the shared size procedure and its wrapper are admitted, so a
-- packed array's size is accepted; a boxed array's size is refused by the array layout, naming
-- the function, not by the procedure id.
--   f0(a, i, x): v3 := a.size; v4 := a[i]; ret v4
private def ubSizeBody : Fir.Code :=
  .bind 3 (.prim (.arr .size) [.var 0]) <|
  .bind 4 (.prim (.arr .get) [.var 0, .var 1]) <|
  .ret (.var 4)

private def ubSizeProg : Fir.Program :=
  { ubFirProg with
    funs := Src.NatMap.insert .leaf 0
      { key := .const 10 [], params := [(0, .tobj), (1, .tobj), (2, .tobj)],
        body := ubSizeBody, vars := 5, joins := 0 } }

private def ubSizeShapesOf (elem : Shape.Shape) : Fir.Shape.FunShapes :=
  { params := [.arr elem none, .word .w64, .word .w64]
    ret := elem
    vars := Src.NatMap.ofList [
      (0, .arr elem none), (1, .word .w64), (2, .word .w64), (3, .nat), (4, elem)] }

private def ubSizeLayoutOf (elem : Shape.Shape) : Cfg.Rc.Raw.ArrLayout :=
  { cert := { funs := Src.NatMap.insert .leaf 0 (ubSizeShapesOf elem) }
    vars := Src.NatMap.insert .leaf 0 (Src.NatMap.ofList [
      (1, .w64), (2, .w64), (3, .w64), (4, .w64)])
    rets := Src.NatMap.insert .leaf 0 .w64 }

private def ubSizeRcOwn : InPlaceOwnCtx :=
  { ubRcOwn with fir := ubSizeProg, own := { source := ubSizeProg, bodies := .leaf } }

private def ubSizeProc : Lir.FunId := Cfg.Rc.ArrayNative.arrBase ipLayout + 5
private def ubSizeWrap : Lir.FunId := Cfg.Rc.ArrayNative.arrOpWrapperId ipLayout 2

private def _guard_59 (_ : Unit) : Bool :=
  (Cfg.Rc.RawGate.allow ipLayout {} .unboxed).contains ubSizeProc
private def _guard_60 (_ : Unit) : Bool :=
  (Cfg.Rc.RawGate.allow ipLayout {} .unboxed).contains ubSizeWrap

-- packed `Array UInt64`: accepted, through either size procedure
private def _guard_61 (_ : Unit) : Bool :=
  Cfg.Rc.Raw.arrLayoutOk ubSizeProg (ubSizeLayoutOf (.word .w64)) == true
private def _guard_62 (_ : Unit) : Bool :=
  (checkUnboxed 1 (some (ubSizeLayoutOf (.word .w64))) (some ubSizeRcOwn)
      (callerOf ubSizeProc) 0 [0, ubSizeProc]).isOk == true
private def _guard_63 (_ : Unit) : Bool :=
  (checkUnboxed 1 (some (ubSizeLayoutOf (.word .w64))) (some ubSizeRcOwn)
      (callerOf ubSizeWrap) 0 [0, ubSizeWrap]).isOk == true

-- boxed `Array Nat`: refused, naming function 0 and the boxed parameter
private def _guard_64 (_ : Unit) : Bool :=
  Cfg.Rc.Raw.arrLayoutOk ubSizeProg (ubSizeLayoutOf .nat) == true
private def _guard_65 (_ : Unit) : Bool :=
  match checkUnboxed 1 (some (ubSizeLayoutOf .nat)) (some ubSizeRcOwn)
      (callerOf ubSizeProc) 0 [0, ubSizeProc] with
    | .error m => hasSub m "reachable user function 0 failed funUnboxedFir check (parameter v0" &&
        !hasSub m "not admitted by @[unboxed]"
    | .ok () => false

-- (UB-8) Negative: missing `arrLayout? = none` or `rcOwn? = none` fails closed
private def _guard_66 (_ : Unit) : Bool :=
  (checkUnboxed 1 none (some ubRcOwn) ubCleanLir 0 [0]).isOk == false
private def _guard_67 (_ : Unit) : Bool :=
  (checkUnboxed 1 (some ubArrLayout) none ubCleanLir 0 [0]).isOk == false

-- (UB-9) Regression: `scalarPrimUnboxed` rejects tagged-only Nat prims (`natGcd`, `natPow`, `natShl`),
-- unsupported `.word` comparison ops, and tagged destinations for raw Nat/word prims
private def _guard_68 (_ : Unit) : Bool :=
  scalarPrimUnboxed ubArrLayout 0 4 .natGcd [.var 1, .var 2] == false
private def _guard_69 (_ : Unit) : Bool :=
  scalarPrimUnboxed ubArrLayout 0 4 .natPow [.var 1, .var 2] == false
private def _guard_70 (_ : Unit) : Bool :=
  scalarPrimUnboxed ubArrLayout 0 4 .natShl [.var 1, .var 2] == false
private def _guard_71 (_ : Unit) : Bool :=
  scalarPrimUnboxed ubArrLayout 0 4 (.word .w64 .decEq) [.var 1, .var 2] == false
private def _guard_72 (_ : Unit) : Bool :=
  scalarPrimUnboxed ubArrLayout 0 4 (.word .w32 .mulWideHi) [.var 1, .var 2] == false
private def _guard_73 (_ : Unit) : Bool :=
  scalarPrimUnboxed ubArrLayout 0 0 .natAdd [.var 1, .var 2] == false
private def _guard_74 (_ : Unit) : Bool :=
  scalarPrimUnboxed ubArrLayout 0 0 (.word .w64 .add) [.var 1, .var 2] == false
private def _guard_75 (_ : Unit) : Bool :=
  scalarPrimUnboxed ubArrLayout 0 4 .natAdd [.var 1, .var 2] == true
private def _guard_76 (_ : Unit) : Bool :=
  scalarPrimUnboxed ubArrLayout 0 4 (.word .w64 .mulWideHi) [.var 1, .var 2] == true
private def _guard_77 (_ : Unit) : Bool :=
  scalarPrimUnboxed ubArrLayout 0 0 .natBlt [.var 1, .var 2] == true
private def _guard_78 (_ : Unit) : Bool :=
  scalarPrimUnboxed ubArrLayout 0 0 .natBeq [.var 1, .lit (.nat 42)] == true
private def _guard_79 (_ : Unit) : Bool :=
  scalarPrimUnboxed ubArrLayout 0 4 .natBlt [.var 1, .var 2] == false

private def ubNatGcdBody : Fir.Code :=
  .bind 4 (.prim .natGcd [.var 1, .var 2]) <|
  .ret (.var 4)

private def ubNatPowBody : Fir.Code :=
  .bind 4 (.prim .natPow [.var 1, .var 2]) <|
  .ret (.var 4)

private def ubNatShlBody : Fir.Code :=
  .bind 4 (.prim .natShl [.var 1, .var 2]) <|
  .ret (.var 4)

private def _guard_80 (_ : Unit) : Bool :=
  unboxedNoCoercions ubFirProg ubArrLayout 0 .leaf ubNatGcdBody == false
private def _guard_81 (_ : Unit) : Bool :=
  unboxedNoCoercions ubFirProg ubArrLayout 0 .leaf ubNatPowBody == false
private def _guard_82 (_ : Unit) : Bool :=
  unboxedNoCoercions ubFirProg ubArrLayout 0 .leaf ubNatShlBody == false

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

private def _guard_83 (_ : Unit) : Bool :=
  funUnboxedFir ubNatGcdProg ubArrLayout 0 == false
private def _guard_84 (_ : Unit) : Bool :=
  funUnboxedFir ubNatPowProg ubArrLayout 0 == false

/-! ## 4. The raw gate's admitted ids on the constructor reuse procedures (`arrReuseBase`) -/

private def testReuseLayout : Cfg.Rc.Native.Layout :=
  { sourceCount := 1, ctors := [pairLamInfo, unitLamInfo] }

private def allowOf (a : Cfg.Rc.RawGate.Annot) : List Lir.FunId :=
  Cfg.Rc.RawGate.allow testReuseLayout {} a

private def reuseIds : List Lir.FunId :=
  [ Cfg.Rc.ArrayNative.arrIsUniqueProc testReuseLayout,
    Cfg.Rc.ArrayNative.arrResetWrapper testReuseLayout 0,
    Cfg.Rc.ArrayNative.arrResetUWrapper testReuseLayout 0,
    Cfg.Rc.ArrayNative.arrReuseWrapper testReuseLayout 0,
    Cfg.Rc.ArrayNative.arrReuseUWrapper testReuseLayout 0 ]

-- `@[unboxed]`, `@[no_rc]` and `@[no_alloc]` admit none of the constructor reuse procedures
private def _guard_85 (_ : Unit) : Bool :=
  reuseIds.all fun g => !(allowOf .unboxed).contains g
private def _guard_86 (_ : Unit) : Bool :=
  reuseIds.all fun g => !(allowOf .noRc).contains g
private def _guard_87 (_ : Unit) : Bool :=
  reuseIds.all fun g => !(allowOf .noAlloc).contains g

-- `@[in_place]` admits the static reset/reuse wrappers and the size classes, not the dynamic ones
private def _guard_88 (_ : Unit) : Bool :=
  (reuseIds.map (allowOf .inPlace).contains) == [false, false, true, false, true]
private def _guard_89 (_ : Unit) : Bool :=
  (allowOf .inPlace).contains (Cfg.Rc.ArrayNative.opsFns testReuseLayout).classFor

-- The semantic `@[no_rc]` route admits the static reset/reuse wrappers only
private def _guard_90 (_ : Unit) : Bool :=
  (reuseIds.map (Cfg.Rc.RawGate.allowStaticRelease testReuseLayout {}).contains) ==
    [false, false, true, false, true]

-- Direct `checkUnboxed` negative control: a raw-program call to `arrReuseUWrapper` is refused
private def ubArrReuseUId : Lir.FunId := Cfg.Rc.ArrayNative.arrReuseUWrapper testReuseLayout 0

private def _guard_91 (_ : Unit) : Bool :=
  (checkUnboxed 1 (some ubArrLayout) (some { ubRcOwn with layout := testReuseLayout })
    (callerOf ubArrReuseUId) 0 [0, ubArrReuseUId]).isOk == false

/-! ## 5. The array-free `Pair` swap on its raw program

Every plain-RC program is lowered by `ArrayPublic.lower`, so an array-free program's raw program
has the runtime layout of an array program. `swapPair` takes a shared `Pair` (the caller reads it
again), so its raw program counts the fields and allocates a fresh cell: `@[no_rc]` and
`@[no_alloc]` refuse it, naming the procedure. When the caller hands the pair over
(`swapMainUnique`), `swapPair` reuses the cell in place and `@[no_rc]` accepts it. -/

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

private def swapMainUnique : Fir.Fun :=
  { key := .const 1201 [], params := [(0, .tobj)], vars := 5, joins := 0
    body := .bind 1 (.prim .natAdd [.var 0, .lit (.nat 1)]) <|
      .bind 2 (.ctor afPairInfo [.var 0, .var 1]) <| .bind 3 (.call 0 [.var 2]) <|
      .bind 4 (.proj 3 afPair 0) (.ret (.var 4)) }

private def swapProgUnique : Fir.Program :=
  { swapProg with funs := Src.NatMap.ofDense [swapPair, swapMainUnique] }

/-- The `@[no_rc]` context of `F` on its raw program, with the raw program. -/
private def swapCtx (F : Fir.Program) :
    Option (Recheck.DefAsserts.CheckCtx × Recheck.DefAsserts.RawProg) := do
  let (bodies, borrows, uniqs) := Live.liveMapFull F
  let P ← Cfg.Rc.generate F bodies
  guard (Cfg.Rc.checkScopedProgram F bodies P borrows uniqs)
  let l ← (Cfg.Rc.ArrayPublic.lower {} F bodies P borrows uniqs).toOption
  let I : Recheck.DefAsserts.RawInput :=
    { fir := F, bodies, cfg := P, borrows, uniqs, roots := l.runtime.roots }
  let R ← I.lower.toOption
  let ctx : Recheck.DefAsserts.CheckCtx :=
    { cfg := P.base, lir := l.runtime.program, frames := [], rawProg := some fun _ => I.lower
      rcOwn := some { fir := F, own := { source := F, bodies, borrows, uniqs } } }
  pure (ctx, R)

private def _guard_92 (_ : Unit) : Bool :=
  swapProg.hasArrPrim == false
private def _guard_93 (_ : Unit) : Bool :=
  (swapCtx swapProg).isSome
private def _guard_94 (_ : Unit) : Bool :=
  (swapCtx swapProgUnique).isSome

-- `@[no_rc]` refuses the shared swap: the raw gate names the count procedure it reaches, and the
-- semantic route refuses it too.
private def _guard_95 (_ : Unit) : Bool :=
  match swapCtx swapProg with
    | some (ctx, R) =>
      match Recheck.DefAsserts.checkNoRcAssert ctx 0 (Src.NatSet.insert .leaf 0) (some R) [] with
      | .error e => e.code == "assert.no_rc" && hasSub e.message "@[no_rc] refused" &&
          hasSub e.message "(the count increment"
      | .ok () => false
    | none => false

-- `@[no_alloc]` refuses the shared swap, naming a count or allocation procedure.
private def _guard_96 (_ : Unit) : Bool :=
  match swapCtx swapProg with
    | some (ctx, R) =>
      match Recheck.DefAsserts.checkNoAllocAssert ctx 0 (some R) [] with
      | .error e => e.code == "assert.no_alloc" && hasSub e.message "@[no_alloc] refused" &&
          (hasSub e.message "(the count increment" || hasSub e.message "(the allocat")
      | .ok () => false
    | none => false

-- `@[no_rc]` accepts the unique swap.
private def _guard_97 (_ : Unit) : Bool :=
  match swapCtx swapProgUnique with
    | some (ctx, R) =>
      (Recheck.DefAsserts.checkNoRcAssert ctx 0 (Src.NatSet.insert .leaf 0) (some R) []).isOk
    | none => false

/-! ## 6. `@[unboxed]` on tagged `Nat` arithmetic, on its raw program

`natStep` adds to a tagged `Nat`: its raw program keeps the checked arithmetic's
`.fail .natOverflow` exit, so `@[unboxed]` refuses it on the raw program, naming the function. -/

private def natStep : Fir.Fun :=
  { key := .const 1210 [], params := [(0, .tobj)], vars := 2, joins := 0
    body := .bind 1 (.prim .natAdd [.var 0, .lit (.nat 1)]) (.ret (.var 1)) }

private def natStepMain : Fir.Fun :=
  { key := .const 1211 [], params := [(0, .tobj)], vars := 2, joins := 0
    body := .bind 1 (.call 0 [.var 0]) (.ret (.var 1)) }

private def natStepProg : Fir.Program :=
  { swapProg with funs := Src.NatMap.ofDense [natStep, natStepMain] }

private def _guard_98 (_ : Unit) : Bool :=
  (swapCtx natStepProg).isSome

-- the raw program of `natStep` has a `natOverflow` exit
private def _guard_99 (_ : Unit) : Bool :=
  match swapCtx natStepProg with
    | some (_, R) => funcHasNatOverflow R.program 0
    | none => false

-- `@[unboxed]` refuses `natStep` on the raw program, naming function 0 and the exit
private def _guard_100 (_ : Unit) : Bool :=
  match swapCtx natStepProg with
    | some (ctx, R) =>
      match Recheck.DefAsserts.checkUnboxedAssert ctx 0 (some R) with
      | .error e => e.code == "assert.unboxed" &&
          hasSub e.message "unboxed: function 0 has a natOverflow exit"
      | .ok () => false
    | none => false


/-- Compiled entry point for `tests-guards` (replaces elaboration-time `#guard`s). -/
def runChecks : IO (Nat × Nat) := do
  let r ← IxCCTests.GuardRunner.Runner.new "Recheck.PerfContractTests"
  r.check "L120" (_guard_1 ())
  r.check "L140" (_guard_2 ())
  r.check "L143" (_guard_3 ())
  r.check "L148" (_guard_4 ())
  r.check "L150" (_guard_5 ())
  r.check "L160" (_guard_6 ())
  r.check "L171" (_guard_7 ())
  r.check "L182" (_guard_8 ())
  r.check "L190" (_guard_9 ())
  r.check "L194" (_guard_10 ())
  r.check "L202" (_guard_11 ())
  r.check "L206" (_guard_12 ())
  r.check "L209" (_guard_13 ())
  r.check "L212" (_guard_14 ())
  r.check "L215" (_guard_15 ())
  r.check "L218" (_guard_16 ())
  r.check "L227" (_guard_17 ())
  r.check "L274" (_guard_18 ())
  r.check "L277" (_guard_19 ())
  r.check "L281" (_guard_20 ())
  r.check "L289" (_guard_21 ())
  r.check "L295" (_guard_22 ())
  r.check "L300" (_guard_23 ())
  r.check "L301" (_guard_24 ())
  r.check "L302" (_guard_25 ())
  r.check "L303" (_guard_26 ())
  r.check "L304" (_guard_27 ())
  r.check "L305" (_guard_28 ())
  r.check "L306" (_guard_29 ())
  r.check "L307" (_guard_30 ())
  r.check "L308" (_guard_31 ())
  r.check "L309" (_guard_32 ())
  r.check "L311" (_guard_33 ())
  r.check "L312" (_guard_34 ())
  r.check "L313" (_guard_35 ())
  r.check "L314" (_guard_36 ())
  r.check "L315" (_guard_37 ())
  r.check "L316" (_guard_38 ())
  r.check "L317" (_guard_39 ())
  r.check "L318" (_guard_40 ())
  r.check "L319" (_guard_41 ())
  r.check "L372" (_guard_42 ())
  r.check "L373" (_guard_43 ())
  r.check "L374" (_guard_44 ())
  r.check "L382" (_guard_45 ())
  r.check "L383" (_guard_46 ())
  r.check "L397" (_guard_47 ())
  r.check "L406" (_guard_48 ())
  r.check "L407" (_guard_49 ())
  r.check "L421" (_guard_50 ())
  r.check "L422" (_guard_51 ())
  r.check "L433" (_guard_52 ())
  r.check "L438" (_guard_53 ())
  r.check "L440" (_guard_54 ())
  r.check "L445" (_guard_55 ())
  r.check "L447" (_guard_56 ())
  r.check "L451" (_guard_57 ())
  r.check "L456" (_guard_58 ())
  r.check "L494" (_guard_59 ())
  r.check "L495" (_guard_60 ())
  r.check "L498" (_guard_61 ())
  r.check "L499" (_guard_62 ())
  r.check "L501" (_guard_63 ())
  r.check "L505" (_guard_64 ())
  r.check "L506" (_guard_65 ())
  r.check "L513" (_guard_66 ())
  r.check "L514" (_guard_67 ())
  r.check "L518" (_guard_68 ())
  r.check "L519" (_guard_69 ())
  r.check "L520" (_guard_70 ())
  r.check "L521" (_guard_71 ())
  r.check "L522" (_guard_72 ())
  r.check "L523" (_guard_73 ())
  r.check "L524" (_guard_74 ())
  r.check "L525" (_guard_75 ())
  r.check "L526" (_guard_76 ())
  r.check "L527" (_guard_77 ())
  r.check "L528" (_guard_78 ())
  r.check "L529" (_guard_79 ())
  r.check "L543" (_guard_80 ())
  r.check "L544" (_guard_81 ())
  r.check "L545" (_guard_82 ())
  r.check "L559" (_guard_83 ())
  r.check "L560" (_guard_84 ())
  r.check "L578" (_guard_85 ())
  r.check "L579" (_guard_86 ())
  r.check "L580" (_guard_87 ())
  r.check "L583" (_guard_88 ())
  r.check "L584" (_guard_89 ())
  r.check "L587" (_guard_90 ())
  r.check "L593" (_guard_91 ())
  r.check "L652" (_guard_92 ())
  r.check "L653" (_guard_93 ())
  r.check "L654" (_guard_94 ())
  r.check "L658" (_guard_95 ())
  r.check "L667" (_guard_96 ())
  r.check "L676" (_guard_97 ())
  r.check "L697" (_guard_98 ())
  r.check "L700" (_guard_99 ())
  r.check "L705" (_guard_100 ())
  r.check "raw admitted" (rawRefusal [1, 2, 3] rawCalls == none)
  r.check "raw single" (rawRefusal [1, 3] rawCalls == some firstRefusal)
  r.check "raw multiple" (rawRefusal [1] rawCalls == some (firstRefusal ++
    ". Other forbidden procedures reached include 3 (the count increment procedure)"))
  r.check "raw malformed" (rawRefusal [1, 2, 3] { rawCalls with funcs := rawCalls.funcs.take 3 } ==
    some "function 0: raw call graph reachability failed")
  r.finish

end IxCCTests.Recheck.PerfContractTests
