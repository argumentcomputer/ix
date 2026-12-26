import IxCC.Own.Plain.Live
import IxCC.Own.Plain.Certificate
import IxCC.Own.Plain.PreLoopAlias
import IxCC.Own.Plain.Proof.PreLoopAlias
import IxCC.Own.Plain.Proof.Owned.Program
import IxCC.Own.Plain.Proof.Owned.EnsureUnique
import IxCCTests.GuardRunner

/-! # Join-Point `@unique` Propagation & Certification Tests (Pillar 3A-Own)

Verifies that:
1. Recursive `for`-loop join points (`jp j [i, arr] true ...`) preserve `@unique` through
   `arrSet` loop-back jumps, allowing `Live.liveMapArrJ` to infer `retUnique = true` and
   `Owned.checkOwnedJ` to certify the function with 0 certificate format changes.
2. Non-unique (aliased) jump sites soundly clear join-point `@unique` masks in both
   `Live.inferUniqs (useJoinUniq := true)` and `Owned.inferJUniq`, and `checkCode` rejects
   forged `@unique` join masks.
-/

set_option autoImplicit false

set_option compiler.extract_closed false

namespace IxCCTests.Own.Plain.UniqTests

open IxCC IxCC.Own.Plain

private def boolFalseKey : Key.CtorKey := .src 810
private def boolTrueKey : Key.CtorKey := .src 811

private def mkProg (body : Fir.Code) (params : List (Fir.Var × Fir.Rep) := [(0, .tobj)]) : Fir.Program :=
  { funs := Src.NatMap.ofDense [{ key := .const 900 [], params, body }]
    size := 1, exports := [0]
    ctors := [{ key := boolFalseKey, tag := 0, arity := 0 },
              { key := boolTrueKey, tag := 1, arity := 0 }]
    known := { boolFalse := some boolFalseKey, boolTrue := some boolTrueKey } }

/-- Recursive `for`-loop over a freshly allocated array `v1 := arrEmpty`:
```
v1 := arrEmpty ()
jp j0 (v2, v3) [rec]:
  v4 := natBlt v2 v0
  case v4 of
  | true =>
      v5 := arrSet v3 v2 42
      v6 := natAdd v2 1
      jmp j0 (v6, v5)
  | false =>
      ret v3
jmp j0 (0, v1)
```
Both `v1` (initial entry) and `v5` (loop-back from `arrSet`) are `@unique`, so `v3` stays `@unique`
inside `j0` and the function returns `@unique`! -/
private def arrLoopBody : Fir.Code :=
  .bind 1 (.prim (.arr .empty) [.lit (.nat 0)]) <|
  .jp 0 [2, 3] true
    (.bind 4 (.prim .natBlt [.var 2, .var 0]) <|
     .case 4
       [ .mk boolTrueKey
           (.bind 5 (.prim (.arr .set) [.var 3, .var 2, .lit (.nat 42)]) <|
            .bind 6 (.prim .natAdd [.var 2, .lit (.nat 1)]) <|
            .jmp 0 [.var 6, .var 5]),
         .mk boolFalseKey (.ret (.var 3)) ]
       none)
    (.jmp 0 [.lit (.nat 0), .var 1])

private def arrLoopProg : Fir.Program := mkProg arrLoopBody

-- 1. `liveMapArrJ` infers `retUnique = true` for `arrLoopProg` (impossible without join `@unique`!)
private def _guard_1 (_ : Unit) : Bool :=
  ((Live.liveMapArrJ arrLoopProg).2.2.getD 0 ([], false)).2 == true

-- 2. `inferJUniq` certifies both params `(v2, v3)` of `j0` as `@unique`!
private def arrLoopRes := Live.liveMapArrJ arrLoopProg
private def arrLoopCode : Code := (arrLoopRes.1.get? 0).getD .trap
private def arrLoopJUniq : JUniq :=
  inferJUniq (Ctx.entryWith [0] (arrLoopRes.2.1.getD 0 []) (arrLoopRes.2.2.getD 0 ([], false)).1)
    arrLoopCode arrLoopRes.2.1 arrLoopRes.2.2 arrLoopProg.ctors arrLoopProg.known

private def _guard_2 (_ : Unit) : Bool :=
  arrLoopJUniq.getD 0 [] == [true, true]

-- 3. `checkOwnedJ` accepts `liveMapArrJ arrLoopProg` with `retUnique = true`!
private def _guard_3 (_ : Unit) : Bool :=
  checkOwnedJ arrLoopProg arrLoopRes.1 arrLoopRes.2.1 arrLoopRes.2.2 false
    (ownSigs arrLoopProg arrLoopRes.1 arrLoopRes.2.1 arrLoopRes.2.2) == true

-- The checker infers no join masks: at the empty triple `j0`'s parameters are not `@unique`, so the
-- `@unique` return of `v3` is refused.
private def _guard_4 (_ : Unit) : Bool :=
  checkOwnedJ arrLoopProg arrLoopRes.1 arrLoopRes.2.1 arrLoopRes.2.2 false {} == false

-- 4. Negative control: exported parameter `v0` (not `@unique`) passed into `j0` must clear `@unique`!
private def aliasedLoopBody : Fir.Code :=
  .jp 0 [1, 2] true
    (.bind 3 (.prim .natBlt [.var 1, .lit (.nat 10)]) <|
     .case 3
       [ .mk boolTrueKey
           (.bind 4 (.prim (.arr .set) [.var 2, .var 1, .lit (.nat 7)]) <|
            .bind 5 (.prim .natAdd [.var 1, .lit (.nat 1)]) <|
            .jmp 0 [.var 5, .var 4]),
         .mk boolFalseKey (.ret (.var 2)) ]
       none)
    (.jmp 0 [.lit (.nat 0), .var 0])

private def aliasedLoopProg : Fir.Program := mkProg aliasedLoopBody
private def aliasedLoopRes := Live.liveMapArrJ aliasedLoopProg
private def aliasedLoopCode : Code := (aliasedLoopRes.1.get? 0).getD .trap
private def aliasedLoopJUniq : JUniq :=
  inferJUniq (Ctx.entryWith [0] (aliasedLoopRes.2.1.getD 0 []) (aliasedLoopRes.2.2.getD 0 ([], false)).1)
    aliasedLoopCode aliasedLoopRes.2.1 aliasedLoopRes.2.2 aliasedLoopProg.ctors aliasedLoopProg.known

-- `v0` is an exported (non-`@unique`) parameter, so param 1 (`v2`) of `j0` MUST be cleared to `false`!
private def _guard_5 (_ : Unit) : Bool :=
  aliasedLoopJUniq.getD 0 [] == [true, false]
private def _guard_6 (_ : Unit) : Bool :=
  ((aliasedLoopRes.2.2.getD 0 ([], false)).2) == false
private def _guard_7 (_ : Unit) : Bool :=
  checkOwnedJ aliasedLoopProg aliasedLoopRes.1 aliasedLoopRes.2.1 aliasedLoopRes.2.2 false
    (ownSigs aliasedLoopProg aliasedLoopRes.1 aliasedLoopRes.2.1 aliasedLoopRes.2.2) == true

-- 5. Negative control: forging `j0 ↦ [true, true]` on `aliasedLoopCode` is REJECTED by `checkCode`!
private def forgedJUniq : JUniq := Src.NatMap.insert .leaf 0 [true, true]
private def _guard_8 (_ : Unit) : Bool :=
  (checkCode .leaf (Ctx.entryWith [0] [] []) aliasedLoopCode .leaf .leaf false
    aliasedLoopProg.ctors aliasedLoopProg.known forgedJUniq).isOk == false

-- 6. `PreLoopAlias`: inserts a fresh SSA alias before non-recursive jump into mutating `jp`!
private def aliasedLoopPre := PreLoopAlias.run aliasedLoopProg
private def aliasedLoopPreBody : Fir.Code :=
  match aliasedLoopPre.fun? 0 with | some fd => fd.body | none => .trap
private def _guard_9 (_ : Unit) : Bool :=
  match aliasedLoopPreBody with
    | .jp 0 [1, 2] true _ (.bind v (.arg (.var 0)) (.jmp 0 [.lit (.nat 0), .var v'])) => v == v' && v ≥ 6
    | _ => false

-- 7. `evalEnsureUnique`: pure no-op on unique (`live 1 .dyn`) & immediate, clones shared (`rc=2`) & static (`.rodata`)!
private def testBody : Own.Body := { ctor := Fir.arrInfo 2, fields := [.lit (.nat 10), .lit (.nat 20)] }
private def mkTestHeap (rc : Nat) (m : Own.OMode) : Own.Heap :=
  { cells := #[.live rc m testBody] }
private def env0 : Own.Env := Src.NatMap.insert .leaf 0 (.loc 0)

-- Unique cell (`rc = 1, .dyn`): no-op (same location `0`, same heap size `1`)!
private def _guard_10 (_ : Unit) : Bool :=
  match evalEnsureUnique env0 (mkTestHeap 1 .dyn) 0 with
    | .ok (.loc 0, H') => H'.size == 1 && H'.cell? 0 == some (.live 1 .dyn testBody)
    | _ => false

-- Shared cell (`rc = 2, .dyn`): clones to fresh unique cell `1` (`rc = 1, .dyn`) and decrements cell `0` to `rc = 1`!
private def _guard_11 (_ : Unit) : Bool :=
  match evalEnsureUnique env0 (mkTestHeap 2 .dyn) 0 with
    | .ok (.loc 1, H') =>
      H'.size == 2 && H'.cell? 0 == some (.live 1 .dyn testBody) && H'.cell? 1 == some (.live 1 .dyn testBody)
    | _ => false

-- Static `.rodata` cell (`rc = 0, .static`): clones to fresh unique cell `1` (`rc = 1, .dyn`), leaves static cell `0` intact!
private def _guard_12 (_ : Unit) : Bool :=
  match evalEnsureUnique env0 (mkTestHeap 0 .static) 0 with
    | .ok (.loc 1, H') =>
      H'.size == 2 && H'.cell? 0 == some (.live 0 .static testBody) && H'.cell? 1 == some (.live 1 .dyn testBody)
    | _ => false

-- Empty array immediate `.ctor0 (Fir.arrInfo 0)`: pure no-op!
private def envEmpty : Own.Env := Src.NatMap.insert .leaf 0 (.ctor0 (Fir.arrInfo 0))
private def _guard_13 (_ : Unit) : Bool :=
  match evalEnsureUnique envEmpty ({} : Own.Heap) 0 with
    | .ok (.ctor0 c, H') => c == Fir.arrInfo 0 && H'.size == 0
    | _ => false

-- 8. `Ctx.ensureUnique`: consumes owned non-unique `v0` and certifies `v1` as `@unique` (and rejects unknown/double-bind)!
private def _guard_14 (_ : Unit) : Bool :=
  match (Ctx.entryWith [0] [] []).ensureUnique 1 0 with
    | .ok Γ' => Γ'.isUniq 1 == true && Γ'.tokens 1 == 1 && Γ'.tokens 0 == 0
    | .error _ => false
private def _guard_15 (_ : Unit) : Bool :=
  ((Ctx.entryWith [0] [] []).ensureUnique 0 0).isOk == false

-- 9. End-to-end pre-loop `ensureUnique` pipeline: `PreLoopAlias.run` -> `Live.liveMapArr` ->
--    `checkOwned` -> `Certificate.proposalFull` -> `Certificate.admit`!
-- `f0` (exported) allocates an array `v1 := arrEmpty ()` and calls `f1` twice (so `f1`'s param `v0`
-- has static `.arr` shape in `Fir.ShapeInfer` but is NOT `@unique` at entry to `f1`).
private def sharedArrCallerBody : Fir.Code :=
  .bind 1 (.prim (.arr .empty) [.lit (.nat 0)]) <|
  .bind 2 (.call 1 [.var 1]) <|
  .bind 3 (.call 1 [.var 1]) <|
  .ret (.var 3)
private def sharedArrProg : Fir.Program :=
  { funs := Src.NatMap.ofDense
      [ { key := .const 900 [], params := [(0, .tobj)], body := sharedArrCallerBody },
        { key := .const 901 [], params := [(0, .tobj)], body := aliasedLoopBody } ]
    size := 2, exports := [0]
    ctors := [{ key := boolFalseKey, tag := 0, arity := 0 },
              { key := boolTrueKey, tag := 1, arity := 0 }]
    known := { boolFalse := some boolFalseKey, boolTrue := some boolTrueKey } }
private def sharedArrPre := PreLoopAlias.run sharedArrProg
private def sharedArrPreRes := Live.liveMapArr sharedArrPre
-- `Live.liveMapArr` emits `.ensureUnique` for the pre-loop alias in `f1` and infers `retUnique = true`
-- for `f1` even though `f1`'s parameter `v0` is shared (not `@unique`)!
private def _guard_16 (_ : Unit) : Bool :=
  mapHasEnsureUnique sharedArrPreRes.1 == true
private def _guard_17 (_ : Unit) : Bool :=
  ((sharedArrPreRes.2.2.getD 1 ([], false)).2) == true
private def _guard_18 (_ : Unit) : Bool :=
  checkOwned sharedArrPre sharedArrPreRes.1 sharedArrPreRes.2.1 sharedArrPreRes.2.2 == true
-- Certificate proposal (`proposalFull` -> `admit`) is admitted!
private def sharedArrProposal :=
  Certificate.proposalFull sharedArrPre sharedArrPreRes.1 sharedArrPreRes.2.1 sharedArrPreRes.2.2
private def _guard_19 (_ : Unit) : Bool :=
  (Certificate.admit sharedArrPre sharedArrProposal).isOk == true

-- 10. Negative control: mixing `.ensureUnique` with `.reset ... uniq := true` is REJECTED by `checkOwned`!
private def boxKey : Key.CtorKey := .src 812
private def boxLamCtor : Lam.CtorInfo := { key := boxKey, tag := 0, arity := 1 }
private def boxFirCtor : Fir.CtorInfo := { key := boxKey, tag := 0, nobj := 1, fieldKinds := [] }
private def mixedSource : Fir.Program :=
  { funs := Src.NatMap.ofDense [{
      key := .const 902 [], params := [(0, .tobj)],
      body := .bind 1 (.arg (.var 0)) (.bind 2 (.ctor boxFirCtor [.lit (.nat 0)]) (.ret (.var 2))) }]
    size := 1, exports := [0]
    ctors := [boxLamCtor]
    known := {} }
private def mixedBadCode : Code :=
  .ensureUnique 1 0
    (.reset 0 1 boxFirCtor [none] true
      (.reuse 2 0 boxFirCtor [.lit (.nat 0)] true (.ret (.var 2))))
private def _guard_20 (_ : Unit) : Bool :=
  checkOwned mixedSource (Src.NatMap.insert .leaf 0 mixedBadCode) .leaf .leaf == false

-- 11. Interprocedural `@unique` across non-recursive bounds-check `jp`s (captured-array promotion +
--     redundant `ensureUnique` pruning): `f0` creates a fresh array and calls non-recursive helper `f1`
--     twice in sequence; `f1` captures its array param across a non-recursive `jp` before `arrSet`!
private def capJpHelperBody : Fir.Code :=
  .bind 1 (.prim (.arr .size) [.var 0]) <|
  .bind 2 (.prim .natBlt [.lit (.nat 0), .var 1]) <|
  .jp 0 [3] false
    (.bind 4 (.prim (.arr .set) [.var 0, .lit (.nat 0), .var 3]) <|
     .bind 5 (.prim (.arr .set) [.var 4, .lit (.nat 0), .var 3]) <|
     .ret (.var 5))
    (.case 2
      [ .mk boolTrueKey (.jmp 0 [.lit (.nat 1)]),
        .mk boolFalseKey (.jmp 0 [.lit (.nat 0)]) ]
      none)
private def capJpCallerBody : Fir.Code :=
  .bind 1 (.prim (.arr .empty) [.lit (.nat 0)]) <|
  .bind 2 (.call 1 [.var 1]) <|
  .bind 3 (.call 1 [.var 2]) <|
  .ret (.var 3)
private def capJpProg : Fir.Program :=
  { funs := Src.NatMap.ofDense
      [ { key := .const 910 [], params := [(0, .tobj)], body := capJpCallerBody },
        { key := .const 911 [], params := [(0, .tobj)], body := capJpHelperBody } ]
    size := 2, exports := [0]
    ctors := [{ key := boolFalseKey, tag := 0, arity := 0 },
              { key := boolTrueKey, tag := 1, arity := 0 }]
    known := { boolFalse := some boolFalseKey, boolTrue := some boolTrueKey } }
private def capJpPre := PreLoopAlias.run capJpProg
private def capJpRes := Live.liveMapArr capJpPre
-- `f1` gets `@unique` param 0 AND `@unique` return, with 0 runtime `ensureUnique` calls (pruned)!
private def _guard_21 (_ : Unit) : Bool :=
  capJpRes.2.2.getD 1 ([], false) == ([true], true)
private def _guard_22 (_ : Unit) : Bool :=
  mapHasEnsureUnique capJpRes.1 == false
private def _guard_23 (_ : Unit) : Bool :=
  checkOwned capJpPre capJpRes.1 capJpRes.2.1 capJpRes.2.2 == true
private def _guard_24 (_ : Unit) : Bool :=
  (Certificate.admit capJpPre (Certificate.proposalFull capJpPre capJpRes.1 capJpRes.2.1 capJpRes.2.2)).isOk == true

-- 12. Self-recursive mutator with `.proj`-derived self-call argument (e.g. divide-and-conquer
--     recursion unpacking `(arr, pivot)` from a pair): `PreLoopAlias` wraps the `.proj` self-call
--     so `f1` param 0 stays `@unique` while pruning redundant `ensureUnique` at `f0 -> f1`!
private def pairKey : Key.CtorKey := .src 813
private def pairLamCtor : Lam.CtorInfo := { key := pairKey, tag := 0, arity := 2 }
private def pairFirCtor : Fir.CtorInfo := { key := pairKey, tag := 0, nobj := 2, fieldKinds := [.shared, .shared] }
private def projSelfBody : Fir.Code :=
  .bind 2 (.prim .natBle [.var 1, .lit (.nat 0)]) <|
  .case 2
    [ .mk boolTrueKey (.ret (.var 0)),
      .mk boolFalseKey
        (.jp 0 [3] false
          (.bind 4 (.prim (.arr .set) [.var 0, .lit (.nat 0), .var 3]) <|
           .bind 5 (.ctor pairFirCtor [.var 4, .lit (.nat 0)]) <|
           .bind 6 (.proj 5 pairKey 0) <|
           .bind 7 (.prim .natSub [.var 1, .lit (.nat 1)]) <|
           .bind 8 (.call 1 [.var 6, .var 7]) <|
           .tcall 1 [.var 8, .var 7])
          (.jmp 0 [.lit (.nat 9)])) ]
    none
private def projSelfCallerBody : Fir.Code :=
  .bind 1 (.prim (.arr .empty) [.lit (.nat 0)]) <|
  .tcall 1 [.var 1, .var 0]
private def projSelfProg : Fir.Program :=
  { funs := Src.NatMap.ofDense
      [ { key := .const 912 [], params := [(0, .tobj)], body := projSelfCallerBody },
        { key := .const 913 [], params := [(0, .tobj), (1, .tobj)], body := projSelfBody } ]
    size := 2, exports := [0]
    ctors := [{ key := boolFalseKey, tag := 0, arity := 0 },
              { key := boolTrueKey, tag := 1, arity := 0 },
              pairLamCtor]
    known := { boolFalse := some boolFalseKey, boolTrue := some boolTrueKey } }
private def projSelfPre := PreLoopAlias.run projSelfProg
private def projSelfRes := Live.liveMapArr projSelfPre
private def _guard_25 (_ : Unit) : Bool :=
  ((projSelfRes.2.2.getD 1 ([], false)).1).getD 0 false == true
private def _guard_26 (_ : Unit) : Bool :=
  ((projSelfRes.2.2.getD 1 ([], false)).2) == true
private def _guard_27 (_ : Unit) : Bool :=
  checkOwned projSelfPre projSelfRes.1 projSelfRes.2.1 projSelfRes.2.2 == true
private def _guard_28 (_ : Unit) : Bool :=
  (Certificate.admit projSelfPre (Certificate.proposalFull projSelfPre projSelfRes.1 projSelfRes.2.1 projSelfRes.2.2)).isOk == true

-- 13. Axiom hygiene fences: zero `sorryAx`, zero custom axioms!
/-- info: 'IxCC.Own.Plain.PreLoopAlias.promoteJoinCaps_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.PreLoopAlias.promoteJoinCaps_sim

/-- info: 'IxCC.Own.Plain.PreLoopAlias.wrapAliases_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.PreLoopAlias.wrapAliases_sim

/-- info: 'IxCC.Own.Plain.PreLoopAlias.run_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.PreLoopAlias.run_refines

/-- info: 'IxCC.Own.Plain.evalEnsureUnique_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.evalEnsureUnique_shape

/-- info: 'IxCC.Own.Plain.ensureUnique_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.ensureUnique_step

/-- info: 'IxCC.Own.Plain.checkOwnedFull_export_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.checkOwnedFull_export_refines

/-- info: 'IxCC.Own.Plain.checkOwnedFull_export_reclaims' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.checkOwnedFull_export_reclaims


/-- Compiled entry point for `tests-guards` (replaces elaboration-time `#guard`s). -/
def runChecks : IO (Nat × Nat) := do
  let r ← IxCCTests.GuardRunner.Runner.new "Own.Plain.UniqTests"
  r.check "L67" (_guard_1 ())
  r.check "L76" (_guard_2 ())
  r.check "L79" (_guard_3 ())
  r.check "L84" (_guard_4 ())
  r.check "L107" (_guard_5 ())
  r.check "L108" (_guard_6 ())
  r.check "L109" (_guard_7 ())
  r.check "L114" (_guard_8 ())
  r.check "L121" (_guard_9 ())
  r.check "L132" (_guard_10 ())
  r.check "L137" (_guard_11 ())
  r.check "L143" (_guard_12 ())
  r.check "L150" (_guard_13 ())
  r.check "L155" (_guard_14 ())
  r.check "L158" (_guard_15 ())
  r.check "L181" (_guard_16 ())
  r.check "L182" (_guard_17 ())
  r.check "L183" (_guard_18 ())
  r.check "L187" (_guard_19 ())
  r.check "L204" (_guard_20 ())
  r.check "L236" (_guard_21 ())
  r.check "L237" (_guard_22 ())
  r.check "L238" (_guard_23 ())
  r.check "L239" (_guard_24 ())
  r.check "L275" (_guard_25 ())
  r.check "L276" (_guard_26 ())
  r.check "L277" (_guard_27 ())
  r.check "L278" (_guard_28 ())
  r.finish

end IxCCTests.Own.Plain.UniqTests
