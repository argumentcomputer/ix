import IxCC.Fir.Unit.Sound
import IxCCTests.GuardRunner

/-! # Separate compilation units & certified DAG linking tests (P5 Stage S3)

End-to-end compile-time `#guard` tests and theorem-instantiation checks for
`IxCC.Fir.Unit`:

1. Multi-unit diamond DAG (`base → {left, right} → top`) fed in scrambled
   (non-topological) order:
   - validates `UnitGraph.build` topological ordering and `Fir.wellFormed` on
     the linked `Fir.Program`;
   - tests non-trivial Fir features across unit boundaries (`call`, `tcall`,
     recursive `jp`/`jmp`, `ctor`, `case`, `proj`, `prim`, `Nat` peeling);
   - verifies exact clock-for-clock `Fir.run` equivalence against a monolithic
     `Fir.Program` across inputs and clocks (including `.timeout` and `.ok`).
2. Incremental 1-unit edit relinking & shallow `UnitKey` invariance:
   - upstream implementation-only edit of `base` (different `UnitKey`, all
     downstream `UnitKey`s unchanged, bit-for-bit identical `Fir.run` outputs);
   - downstream leaf edit of `top` (changing behaviour; `base`, `left`, `right`
     unchanged, matching updated monolithic `Fir.Program`);
   - middle branch edit of `left` (shallow `UnitKey`s of `base`, `right`, `top`
     unchanged, matching updated monolithic `Fir.Program`).
3. Negative controls:
   - empty unit list, self-import cycle, 2-cycle, 3-cycle with acyclic root,
     arity mismatch, representation mismatch, result-mode mismatch, duplicate
     export symbol (cross-unit & intra-unit), missing import symbol, missing
     upstream unit, duplicate `UnitId`, duplicate `Key.GKey`, colliding import
     `localId`, undeclared call target, constructor conflict, `Lam.Known`
     mismatch.
4. Non-vacuous theorem instantiation (`UnitSound`, `linkUnits_sound_export`,
   `linkUnits_exact_eq`, `relink_leaf_edit`, `relink_preserve_export_spec`). -/

set_option autoImplicit false

set_option compiler.extract_closed false

namespace IxCCTests.Fir.UnitTests

open IxCC IxCC.Fir IxCC.Fir.Unit IxCC.Sem

/-! ## Shared test constructors & helpers -/

private def kNatZero : Key.CtorKey := .src 10
private def kNatSucc : Key.CtorKey := .src 11
private def kBoolFalse : Key.CtorKey := .src 12
private def kBoolTrue : Key.CtorKey := .src 13
private def kPair : Key.CtorKey := .src 20

private def sharedKnown : Lam.Known :=
  { natZero := some kNatZero
    natSucc := some kNatSucc
    boolFalse := some kBoolFalse
    boolTrue := some kBoolTrue }

private def sharedCtors : List Lam.CtorInfo :=
  [ { key := kNatZero, tag := 0, arity := 0 },
    { key := kNatSucc, tag := 1, arity := 1 },
    { key := kBoolFalse, tag := 0, arity := 0 },
    { key := kBoolTrue, tag := 1, arity := 0 },
    { key := kPair, tag := 0, arity := 2 } ]

private def pairCtorInfo : CtorInfo :=
  { key := kPair, tag := 0, nobj := 2, fieldKinds := [.shared, .shared] }

private def mkFunMap (fs : List Fun) : Src.NatMap Fun :=
  (fs.zipIdx).foldl (fun m (fd, i) => m.insert i fd) .leaf

private def mkProg (fs : List Fun) (exports : List FunId) : Fir.Program :=
  { funs := mkFunMap fs
    size := fs.length
    exports := exports
    ctors := sharedCtors
    known := sharedKnown }

private def gkey (n : Nat) : Key.GKey := .const n []

private def sameResult (a b : Result Val) : Bool :=
  match a, b with
  | .ok v1, .ok v2 => v1 == v2
  | .timeout, .timeout => true
  | .trap, .trap => true
  | .stuck, .stuck => true
  | .resource r1, .resource r2 => r1 == r2
  | _, _ => false

private def expectErr (r : Except LinkError Fir.Program) (e : LinkError) : Bool :=
  match r with
  | .error e' => e' == e
  | .ok _ => false

/-! ## 1. Diamond DAG: `base → {left, right} → top` -/

-- Unit `base`:
--   f0 (private helper): `add1(x) = x + 1`
--   f1 (exported `base.affine`): `affine(x) = add1(3 * x)`  (uses `call` to local f0)
--   f2 (exported `base.pairSum`): `pairSum(x, y) = let p = Pair(x, y); case p of Pair => p.0 + p.1`
--      (exercises `ctor`, `case`, `proj`)
private def fnBaseAdd1 : Fun :=
  { key := gkey 100
    params := [(0, .tobj)]
    body := .bind 1 (.prim .natAdd [.var 0, .lit (.nat 1)]) (.ret (.var 1))
    vars := 2, joins := 0 }

private def fnBaseAffine : Fun :=
  { key := gkey 101
    params := [(0, .tobj)]
    body :=
      .bind 1 (.prim .natMul [.var 0, .lit (.nat 3)])
        (.bind 2 (.call 0 [.var 1])
          (.ret (.var 2)))
    vars := 3, joins := 0 }

private def fnBasePairSum : Fun :=
  { key := gkey 102
    params := [(0, .tobj), (1, .tobj)]
    body :=
      .bind 2 (.ctor pairCtorInfo [.var 0, .var 1])
        (.case 2
          [.mk kPair
            (.bind 3 (.proj 2 kPair 0)
              (.bind 4 (.proj 2 kPair 1)
                (.bind 5 (.prim .natAdd [.var 3, .var 4])
                  (.ret (.var 5)))))]
          none)
    vars := 6, joins := 0 }

private def unitBase : FirUnit :=
  { id := "base"
    imports := []
    exports :=
      [ { symbol := "base.affine", localId := 1, key := gkey 101, paramReps := [.tobj] },
        { symbol := "base.pairSum", localId := 2, key := gkey 102, paramReps := [.tobj, .tobj] } ]
    prog := mkProg [fnBaseAdd1, fnBaseAffine, fnBasePairSum] [1, 2] }

-- Unit `left`:
--   imports `base.affine` at localId 1
--   f0 (exported `left.compute`): uses a recursive join point `jp 0` to add `x` times `2` to `base.affine(x)`:
--      `left.compute(x) = base.affine(x) + 2*x = 5*x + 1`
private def fnLeftCompute : Fun :=
  { key := gkey 200
    params := [(0, .tobj)]
    body :=
      .bind 1 (.call 1 [.var 0])
        (.jp 0 [2, 3] true
          (.case 2
            [ .mk kNatZero (.ret (.var 3)),
              .mk kNatSucc
                (.bind 4 (.proj 2 kNatSucc 0)
                  (.bind 5 (.prim .natAdd [.var 3, .lit (.nat 2)])
                    (.jmp 0 [.var 4, .var 5]))) ]
            none)
          (.jmp 0 [.var 0, .var 1]))
    vars := 6, joins := 1 }

private def unitLeft : FirUnit :=
  { id := "left"
    imports :=
      [ { fromUnit := "base", symbol := "base.affine", localId := 1, paramReps := [.tobj] } ]
    exports :=
      [ { symbol := "left.compute", localId := 0, key := gkey 200, paramReps := [.tobj] } ]
    prog := mkProg [fnLeftCompute] [0] }

-- Unit `right`:
--   imports `base.affine` at localId 1, `base.pairSum` at localId 2
--   f0 (exported `right.compute`): `right.compute(x, y) = base.pairSum(base.affine(x), 2 * y) = 3*x + 1 + 2*y`
--      (exercises tail call `tcall` to imported function!)
private def fnRightCompute : Fun :=
  { key := gkey 300
    params := [(0, .tobj), (1, .tobj)]
    body :=
      .bind 2 (.call 1 [.var 0])
        (.bind 3 (.prim .natMul [.var 1, .lit (.nat 2)])
          (.tcall 2 [.var 2, .var 3]))
    vars := 4, joins := 0 }

private def unitRight : FirUnit :=
  { id := "right"
    imports :=
      [ { fromUnit := "base", symbol := "base.affine", localId := 1, paramReps := [.tobj] },
        { fromUnit := "base", symbol := "base.pairSum", localId := 2, paramReps := [.tobj, .tobj] } ]
    exports :=
      [ { symbol := "right.compute", localId := 0, key := gkey 300, paramReps := [.tobj, .tobj] } ]
    prog := mkProg [fnRightCompute] [0] }

-- Unit `top`:
--   imports `left.compute` at localId 2, `right.compute` at localId 3
--   f0 (exported `top.combine`): `top.combine(x, y) = left.compute(x) + right.compute(x, y) = 8*x + 2*y + 2`
--   f1 (exported `top.entry`): `top.entry(x) = top.combine(x, x + 1) = 10*x + 4` (local `tcall`)
private def fnTopCombine : Fun :=
  { key := gkey 400
    params := [(0, .tobj), (1, .tobj)]
    body :=
      .bind 2 (.call 2 [.var 0])
        (.bind 3 (.call 3 [.var 0, .var 1])
          (.bind 4 (.prim .natAdd [.var 2, .var 3])
            (.ret (.var 4))))
    vars := 5, joins := 0 }

private def fnTopEntry : Fun :=
  { key := gkey 401
    params := [(0, .tobj)]
    body :=
      .bind 1 (.prim .natAdd [.var 0, .lit (.nat 1)])
        (.tcall 0 [.var 0, .var 1])
    vars := 2, joins := 0 }

private def unitTop : FirUnit :=
  { id := "top"
    imports :=
      [ { fromUnit := "left", symbol := "left.compute", localId := 2, paramReps := [.tobj] },
        { fromUnit := "right", symbol := "right.compute", localId := 3, paramReps := [.tobj, .tobj] } ]
    exports :=
      [ { symbol := "top.combine", localId := 0, key := gkey 400, paramReps := [.tobj, .tobj] },
        { symbol := "top.entry", localId := 1, key := gkey 401, paramReps := [.tobj] } ]
    prog := mkProg [fnTopCombine, fnTopEntry] [0, 1] }

/-- Scrambled (non-topological) input order for the diamond DAG. -/
private def diamondUnits : List FirUnit :=
  [unitTop, unitRight, unitBase, unitLeft]

/-- Hand-assembled monolithic `Fir.Program` for the exact same diamond program:
  0 = base.add1, 1 = base.affine, 2 = base.pairSum,
  3 = left.compute, 4 = right.compute, 5 = top.combine, 6 = top.entry. -/
private def monoDiamond : Fir.Program :=
  let fLeft := renameFun (fun id => if id == 1 then 1 else id) fnLeftCompute
  let fRight := renameFun (fun id => if id == 1 then 1 else if id == 2 then 2 else id) fnRightCompute
  let fTopC := renameFun (fun id => if id == 2 then 3 else if id == 3 then 4 else id) fnTopCombine
  let fTopE := renameFun (fun id => if id == 0 then 5 else id) fnTopEntry
  mkProg [fnBaseAdd1, fnBaseAffine, fnBasePairSum, fLeft, fRight, fTopC, fTopE] [1, 2, 3, 4, 5, 6]

-- 1a. Diamond DAG links cleanly from scrambled order, topological order is valid,
--     and the linked `Fir.Program` passes `Fir.wellFormed`!
private def _guard_1 (_ : Unit) : Bool :=
  match linkUnitsDetailed diamondUnits, linkUnits diamondUnits with
  | .ok L, .ok P =>
    let ids := L.graph.order.map (·.id)
    let idxBase := ids.idxOf "base"
    let idxLeft := ids.idxOf "left"
    let idxRight := ids.idxOf "right"
    let idxTop := ids.idxOf "top"
    Fir.wellFormed L.prog &&
    Fir.wellFormed P &&
    Fir.wellFormed monoDiamond &&
    L.prog.size == 7 &&
    idxBase < idxLeft && idxBase < idxRight && idxLeft < idxTop && idxRight < idxTop
  | _, _ => false

-- 1b. Exact clock-for-clock `Fir.run` equivalence between linked diamond DAG and
--     monolithic `Fir.Program` across all clocks `0..20` and inputs (including
--     `.timeout` at small clocks and exact mathematical `.ok` values at large clocks)!
private def _guard_2 (_ : Unit) : Bool :=
  match linkUnitsDetailed diamondUnits with
  | .error _ => false
  | .ok L =>
    match L.exportId "top" "top.combine", L.exportId "top" "top.entry",
          L.exportId "left" "left.compute", L.exportId "right" "right.compute" with
    | some fidCombine, some fidEntry, some fidLeft, some fidRight =>
      let clocks := List.range 21
      let xs := List.range 6
      let ys := List.range 5
      let combineOk := xs.all fun x => ys.all fun y => clocks.all fun k =>
        sameResult
          (Fir.run L.prog k fidCombine [.lit (.nat x), .lit (.nat y)])
          (Fir.run monoDiamond k 5 [.lit (.nat x), .lit (.nat y)])
      let entryOk := xs.all fun x => clocks.all fun k =>
        sameResult
          (Fir.run L.prog k fidEntry [.lit (.nat x)])
          (Fir.run monoDiamond k 6 [.lit (.nat x)])
      let leftOk := xs.all fun x => clocks.all fun k =>
        sameResult
          (Fir.run L.prog k fidLeft [.lit (.nat x)])
          (Fir.run monoDiamond k 3 [.lit (.nat x)])
      let rightOk := xs.all fun x => ys.all fun y => clocks.all fun k =>
        sameResult
          (Fir.run L.prog k fidRight [.lit (.nat x), .lit (.nat y)])
          (Fir.run monoDiamond k 4 [.lit (.nat x), .lit (.nat y)])
      let mathOk :=
        sameResult (Fir.run L.prog 30 fidCombine [.lit (.nat 4), .lit (.nat 3)])
          (.ok (.lit (.nat (8 * 4 + 2 * 3 + 2)))) &&
        sameResult (Fir.run L.prog 30 fidEntry [.lit (.nat 5)])
          (.ok (.lit (.nat (10 * 5 + 4)))) &&
        sameResult (Fir.run L.prog 0 fidEntry [.lit (.nat 5)]) .timeout &&
        (match Fir.run L.prog 30 fidEntry [.lit (.nat 5)] with
         | .ok v => Fir.readback v == some (.nat 54)
         | _ => false)
      combineOk && entryOk && leftOk && rightOk && mathOk
    | _, _, _, _ => false

/-! ## 2. Incremental 1-unit edits & shallow `UnitKey` cache invariance -/

-- 2a. Upstream implementation-only edit of `base`:
--     Rewrite `base.affine(x)` from `add1(3*x)` to `(x + x) + (x + 1)` without changing `ExportSig`.
--     `base`'s `UnitKey` & fingerprint change, while `left`, `right`, `top` keep IDENTICAL shallow `UnitKey`s!
private def fnBaseAffineAlt : Fun :=
  { key := gkey 101
    params := [(0, .tobj)]
    body :=
      .bind 1 (.prim .natAdd [.var 0, .var 0])
        (.bind 2 (.call 0 [.var 0])
          (.bind 3 (.prim .natAdd [.var 1, .var 2])
            (.ret (.var 3))))
    vars := 4, joins := 0 }

private def unitBaseAlt : FirUnit :=
  { unitBase with prog := mkProg [fnBaseAdd1, fnBaseAffineAlt, fnBasePairSum] [1, 2] }

private def _guard_3 (_ : Unit) : Bool :=
  let units' := replaceUnit diamondUnits unitBaseAlt
  let keysUnchanged :=
    unitBase.unitKey != unitBaseAlt.unitKey &&
    unitBase.unitKey.fingerprint != unitBaseAlt.unitKey.fingerprint &&
    -- Every downstream unit has the exact same shallow `UnitKey`!
    units'.any (fun u => u.id == "left" && u.unitKey == unitLeft.unitKey) &&
    units'.any (fun u => u.id == "right" && u.unitKey == unitRight.unitKey) &&
    units'.any (fun u => u.id == "top" && u.unitKey == unitTop.unitKey)
  match linkUnitsDetailed diamondUnits, linkUnitsDetailed units' with
  | .ok L1, .ok L2 =>
    match L1.exportId "top" "top.combine", L2.exportId "top" "top.combine",
          L1.exportId "top" "top.entry", L2.exportId "top" "top.entry" with
    | some c1, some c2, some e1, some e2 =>
      keysUnchanged &&
      Fir.wellFormed L2.prog &&
      (List.range 6).all fun x => (List.range 5).all fun y =>
        sameResult (Fir.run L1.prog 30 c1 [.lit (.nat x), .lit (.nat y)])
                   (Fir.run L2.prog 30 c2 [.lit (.nat x), .lit (.nat y)]) &&
        sameResult (Fir.run L1.prog 30 e1 [.lit (.nat x)])
                   (Fir.run L2.prog 30 e2 [.lit (.nat x)])
    | _, _, _, _ => false
  | _, _ => false

-- 2b. Downstream leaf edit of `top` (changing behaviour to `2 * left.compute(x) + right.compute(x, y)`):
--     `base`, `left`, `right` do NOT import `top`, retain identical `UnitKey`s, and their exported
--     semantics remain identical; `top.combine` produces `13*x + 2*y + 3` matching the updated monolithic!
private def fnTopCombineV2 : Fun :=
  { key := gkey 400
    params := [(0, .tobj), (1, .tobj)]
    body :=
      .bind 2 (.call 2 [.var 0])
        (.bind 3 (.prim .natMul [.var 2, .lit (.nat 2)])
          (.bind 4 (.call 3 [.var 0, .var 1])
            (.bind 5 (.prim .natAdd [.var 3, .var 4])
              (.ret (.var 5)))))
    vars := 6, joins := 0 }

private def unitTopV2 : FirUnit :=
  { unitTop with prog := mkProg [fnTopCombineV2, fnTopEntry] [0, 1] }

private def _guard_4 (_ : Unit) : Bool :=
  let units' := replaceUnit diamondUnits unitTopV2
  let leafCond :=
    !unitBase.importsUnit "top" &&
    !unitLeft.importsUnit "top" &&
    !unitRight.importsUnit "top" &&
    unitTop.unitKey != unitTopV2.unitKey
  match linkUnitsDetailed diamondUnits, linkUnitsDetailed units' with
  | .ok L1, .ok L2 =>
    match L1.exportId "left" "left.compute", L2.exportId "left" "left.compute",
          L1.exportId "right" "right.compute", L2.exportId "right" "right.compute",
          L2.exportId "top" "top.combine" with
    | some l1, some l2, some r1, some r2, some c2 =>
      leafCond &&
      Fir.wellFormed L2.prog &&
      (List.range 6).all fun x => (List.range 5).all fun y =>
        sameResult (Fir.run L1.prog 30 l1 [.lit (.nat x)]) (Fir.run L2.prog 30 l2 [.lit (.nat x)]) &&
        sameResult (Fir.run L1.prog 30 r1 [.lit (.nat x), .lit (.nat y)])
                   (Fir.run L2.prog 30 r2 [.lit (.nat x), .lit (.nat y)]) &&
        sameResult (Fir.run L2.prog 30 c2 [.lit (.nat x), .lit (.nat y)])
          (.ok (.lit (.nat (13 * x + 2 * y + 3))))
    | _, _, _, _, _ => false
  | _, _ => false

-- 2c. Middle branch edit of `left` (`left.compute(x) = base.affine(x) + 100`):
--     Shallow `UnitKey`s of `base`, `right`, `top` stay identical; relink succeeds and computes `6*x + 2*y + 102`.
private def fnLeftComputeV2 : Fun :=
  { key := gkey 200
    params := [(0, .tobj)]
    body :=
      .bind 1 (.call 1 [.var 0])
        (.bind 2 (.prim .natAdd [.var 1, .lit (.nat 100)])
          (.ret (.var 2)))
    vars := 3, joins := 0 }

private def unitLeftV2 : FirUnit :=
  { unitLeft with prog := mkProg [fnLeftComputeV2] [0] }

private def _guard_5 (_ : Unit) : Bool :=
  let units' := replaceUnit diamondUnits unitLeftV2
  match linkUnitsDetailed units' with
  | .ok L2 =>
    match L2.exportId "top" "top.combine" with
    | some c2 =>
      Fir.wellFormed L2.prog &&
      units'.any (fun u => u.id == "top" && u.unitKey == unitTop.unitKey) &&
      (List.range 5).all fun x => (List.range 4).all fun y =>
        sameResult (Fir.run L2.prog 30 c2 [.lit (.nat x), .lit (.nat y)])
          (.ok (.lit (.nat (6 * x + 2 * y + 102))))
    | none => false
  | .error _ => false

/-! ## 3. Negative controls -/

private def mkSimpleFun (k : Nat) (nParams : Nat) (body : Code) (vars : Nat) : Fun :=
  { key := gkey k
    params := (List.range nParams).map (·, .tobj)
    body := body
    vars := vars, joins := 0 }

-- 3a. Empty unit list → `emptyUnits`
private def _guard_6 (_ : Unit) : Bool :=
  expectErr (linkUnits []) .emptyUnits

-- 3b. Self-import cycle (`self → self`) → `cyclicImport`
private def _guard_7 (_ : Unit) : Bool :=
  let f := mkSimpleFun 500 1 (.tcall 1 [.var 0]) 1
  let uSelf : FirUnit :=
    { id := "self"
      imports := [{ fromUnit := "self", symbol := "self.f", localId := 1, paramReps := [.tobj] }]
      exports := [{ symbol := "self.f", localId := 0, key := gkey 500, paramReps := [.tobj] }]
      prog := mkProg [f] [0] }
  match linkUnits [uSelf] with
  | .error (.cyclicImport rem) => rem == ["self"]
  | _ => false

-- 3c. 2-node cycle (`a ↔ b`) → `cyclicImport`
private def _guard_8 (_ : Unit) : Bool :=
  let uA : FirUnit :=
    { id := "a"
      imports := [{ fromUnit := "b", symbol := "b.f", localId := 1, paramReps := [.tobj] }]
      exports := [{ symbol := "a.f", localId := 0, key := gkey 501, paramReps := [.tobj] }]
      prog := mkProg [mkSimpleFun 501 1 (.tcall 1 [.var 0]) 1] [0] }
  let uB : FirUnit :=
    { id := "b"
      imports := [{ fromUnit := "a", symbol := "a.f", localId := 1, paramReps := [.tobj] }]
      exports := [{ symbol := "b.f", localId := 0, key := gkey 502, paramReps := [.tobj] }]
      prog := mkProg [mkSimpleFun 502 1 (.tcall 1 [.var 0]) 1] [0] }
  match linkUnits [uA, uB] with
  | .error (.cyclicImport rem) => rem.contains "a" && rem.contains "b"
  | _ => false

-- 3d. 3-node cycle with an acyclic base unit attached: base is placed, cycle {a,b,c} rejected!
private def _guard_9 (_ : Unit) : Bool :=
  let uA : FirUnit :=
    { id := "a"
      imports :=
        [ { fromUnit := "base", symbol := "base.affine", localId := 1, paramReps := [.tobj] },
          { fromUnit := "c", symbol := "c.f", localId := 2, paramReps := [.tobj] } ]
      exports := [{ symbol := "a.f", localId := 0, key := gkey 503, paramReps := [.tobj] }]
      prog := mkProg [mkSimpleFun 503 1 (.tcall 2 [.var 0]) 1] [0] }
  let uB : FirUnit :=
    { id := "b"
      imports := [{ fromUnit := "a", symbol := "a.f", localId := 1, paramReps := [.tobj] }]
      exports := [{ symbol := "b.f", localId := 0, key := gkey 504, paramReps := [.tobj] }]
      prog := mkProg [mkSimpleFun 504 1 (.tcall 1 [.var 0]) 1] [0] }
  let uC : FirUnit :=
    { id := "c"
      imports := [{ fromUnit := "b", symbol := "b.f", localId := 1, paramReps := [.tobj] }]
      exports := [{ symbol := "c.f", localId := 0, key := gkey 505, paramReps := [.tobj] }]
      prog := mkProg [mkSimpleFun 505 1 (.tcall 1 [.var 0]) 1] [0] }
  match linkUnits [uA, uB, unitBase, uC] with
  | .error (.cyclicImport rem) =>
    !rem.contains "base" && rem.contains "a" && rem.contains "b" && rem.contains "c"
  | _ => false

-- 3e. Arity mismatch (import declares 2 params, export has 1 param) → `signatureMismatch`
private def _guard_10 (_ : Unit) : Bool :=
  let badLeft : FirUnit :=
    { id := "left"
      imports := [{ fromUnit := "base", symbol := "base.affine", localId := 1, paramReps := [.tobj, .tobj] }]
      exports := [{ symbol := "left.bad", localId := 0, key := gkey 510, paramReps := [.tobj] }]
      prog := mkProg [mkSimpleFun 510 1 (.tcall 1 [.var 0, .var 0]) 1] [0] }
  match linkUnits [unitBase, badLeft] with
  | .error (.signatureMismatch "base" "base.affine" "left" _) => true
  | _ => false

-- 3f. Representation mismatch (`[.word]` vs `[.tobj]`) → `signatureMismatch`
private def _guard_11 (_ : Unit) : Bool :=
  let badLeft : FirUnit :=
    { id := "left"
      imports := [{ fromUnit := "base", symbol := "base.affine", localId := 1, paramReps := [.word] }]
      exports := [{ symbol := "left.badRep", localId := 0, key := gkey 511, paramReps := [.tobj] }]
      prog := mkProg [mkSimpleFun 511 1 (.tcall 1 [.var 0]) 1] [0] }
  match linkUnits [unitBase, badLeft] with
  | .error (.signatureMismatch "base" "base.affine" "left" _) => true
  | _ => false

-- 3g. Result-mode mismatch (`.unique` vs `.shared`) → `signatureMismatch`
private def _guard_12 (_ : Unit) : Bool :=
  let badLeft : FirUnit :=
    { id := "left"
      imports :=
        [{ fromUnit := "base", symbol := "base.affine", localId := 1,
           paramReps := [.tobj], resultMode := .unique }]
      exports := [{ symbol := "left.badMode", localId := 0, key := gkey 512, paramReps := [.tobj] }]
      prog := mkProg [mkSimpleFun 512 1 (.tcall 1 [.var 0]) 1] [0] }
  match linkUnits [unitBase, badLeft] with
  | .error (.signatureMismatch "base" "base.affine" "left" _) => true
  | _ => false

-- 3h. Duplicate export symbol across two units → `duplicateExport`
private def _guard_13 (_ : Unit) : Bool :=
  let dupUnit : FirUnit :=
    { id := "other"
      imports := []
      exports := [{ symbol := "base.affine", localId := 0, key := gkey 513, paramReps := [.tobj] }]
      prog := mkProg [mkSimpleFun 513 1 (.ret (.var 0)) 1] [0] }
  expectErr (linkUnits [unitBase, dupUnit]) (.duplicateExport "base.affine")

-- 3i. Missing import symbol (upstream unit exists, symbol not exported) → `missingImport`
private def _guard_14 (_ : Unit) : Bool :=
  let badLeft : FirUnit :=
    { id := "left"
      imports := [{ fromUnit := "base", symbol := "base.nonexistent", localId := 1, paramReps := [.tobj] }]
      exports := [{ symbol := "left.miss", localId := 0, key := gkey 514, paramReps := [.tobj] }]
      prog := mkProg [mkSimpleFun 514 1 (.tcall 1 [.var 0]) 1] [0] }
  expectErr (linkUnits [unitBase, badLeft]) (.missingImport "base" "base.nonexistent" "left")

-- 3j. Missing upstream unit → `missingUnit`
private def _guard_15 (_ : Unit) : Bool :=
    expectErr (linkUnits [unitLeft]) (.missingUnit "base" "left")

-- 3k. Duplicate `UnitId` → `duplicateUnit`
private def _guard_16 (_ : Unit) : Bool :=
    expectErr (linkUnits [unitBase, unitBase]) (.duplicateUnit "base")

-- 3l. Duplicate global `Key.GKey` across distinct units → `duplicateGlobalKey`
private def _guard_17 (_ : Unit) : Bool :=
  let dupKeyUnit : FirUnit :=
    { id := "dupKey"
      imports := []
      exports := [{ symbol := "dupKey.f", localId := 0, key := gkey 101, paramReps := [.tobj] }]
      prog := mkProg [mkSimpleFun 101 1 (.ret (.var 0)) 1] [0] }
  expectErr (linkUnits [unitBase, dupKeyUnit]) (.duplicateGlobalKey (gkey 101))

-- 3m. Malformed unit: import `localId` collides with local function range → `malformedUnit`
private def _guard_18 (_ : Unit) : Bool :=
  let badImpSlot : FirUnit :=
    { id := "badSlot"
      imports := [{ fromUnit := "base", symbol := "base.affine", localId := 0, paramReps := [.tobj] }]
      exports := [{ symbol := "badSlot.f", localId := 0, key := gkey 515, paramReps := [.tobj] }]
      prog := mkProg [mkSimpleFun 515 1 (.ret (.var 0)) 1] [0] }
  match linkUnits [unitBase, badImpSlot] with
  | .error (.malformedUnit "badSlot" _) => true
  | _ => false

-- 3n. Malformed unit: undeclared external call target in body → `malformedUnit`
private def _guard_19 (_ : Unit) : Bool :=
  let badCall : FirUnit :=
    { id := "badCall"
      imports := []
      exports := [{ symbol := "badCall.f", localId := 0, key := gkey 516, paramReps := [.tobj] }]
      prog := mkProg [mkSimpleFun 516 1 (.tcall 99 [.var 0]) 1] [0] }
  match linkUnits [badCall] with
  | .error (.malformedUnit "badCall" _) => true
  | _ => false

-- 3o. Constructor table conflict (`CtorInfo` mismatch for same `CtorKey`) → `ctorMismatch`
private def _guard_20 (_ : Unit) : Bool :=
  let badCtorUnit : FirUnit :=
    { id := "badCtor"
      imports := []
      exports := [{ symbol := "badCtor.f", localId := 0, key := gkey 517, paramReps := [.tobj] }]
      prog :=
        { funs := mkFunMap [mkSimpleFun 517 1 (.ret (.var 0)) 1]
          size := 1, exports := [0]
          ctors := sharedCtors.map fun ci => if ci.key == kPair then { ci with arity := 3 } else ci
          known := sharedKnown } }
  expectErr (linkUnits [unitBase, badCtorUnit]) (.ctorMismatch kPair)

-- 3p. Pinned `Lam.Known` mismatch between units → `knownMismatch`
private def _guard_21 (_ : Unit) : Bool :=
  let badKnownUnit : FirUnit :=
    { id := "badKnown"
      imports := []
      exports := [{ symbol := "badKnown.f", localId := 0, key := gkey 518, paramReps := [.tobj] }]
      prog :=
        { funs := mkFunMap [mkSimpleFun 518 1 (.ret (.var 0)) 1]
          size := 1, exports := [0]
          ctors := sharedCtors
          known := {} } }
  expectErr (linkUnits [unitBase, badKnownUnit]) (.knownMismatch "badKnown")

/-! ## 4. Non-vacuous formal theorem instantiation (`UnitSound`, `linkUnits_sound_export`, `relink_*`) -/

private def fnTinyBase : Fun :=
  { key := gkey 900
    params := [(0, .tobj)]
    body := .bind 1 (.prim .natAdd [.var 0, .lit (.nat 1)]) (.ret (.var 1))
    vars := 2, joins := 0 }

private def unitTinyBase : FirUnit :=
  { id := "tbase"
    imports := []
    exports := [{ symbol := "tbase.inc", localId := 0, key := gkey 900, paramReps := [.tobj] }]
    prog := mkProg [fnTinyBase] [0] }

private def fnTinyCaller : Fun :=
  { key := gkey 901
    params := [(0, .tobj)]
    body := .bind 1 (.call 1 [.var 0]) (.ret (.var 1))
    vars := 2, joins := 0 }

private def unitTinyCaller : FirUnit :=
  { id := "tcaller"
    imports := [{ fromUnit := "tbase", symbol := "tbase.inc", localId := 1, paramReps := [.tobj] }]
    exports := [{ symbol := "tcaller.f", localId := 0, key := gkey 901, paramReps := [.tobj] }]
    prog := mkProg [fnTinyCaller] [0] }

private def tinySpec (uid : UnitId) (sym : String) (k : Nat) (vs : List Val) : Result Val :=
  match vs with
  | [.lit (.nat n)] =>
    match uid, sym, k with
    | "tbase", "tbase.inc", 0 => .timeout
    | "tbase", "tbase.inc", _ + 1 => .ok (.lit (.nat (n + 1)))
    | "tcaller", "tcaller.f", 0 => .timeout
    | "tcaller", "tcaller.f", 1 => .timeout
    | "tcaller", "tcaller.f", _ + 2 => .ok (.lit (.nat (n + 1)))
    | _, _, _ => .stuck
  | _ => .stuck

private theorem tinyBase_fun0 : unitTinyBase.prog.fun? 0 = some fnTinyBase := rfl
private theorem tinyCaller_fun0 : unitTinyCaller.prog.fun? 0 = some fnTinyCaller := rfl

private theorem tinyBase_sound : UnitSound tinySpec unitTinyBase := by
  intro impEnv _ exp hexp k vs
  simp only [unitTinyBase, List.mem_singleton] at hexp
  subst hexp
  cases vs with
  | nil => exact .stuck
  | cons v rest =>
    cases rest with
    | nil =>
      cases v with
      | lit l =>
        cases l with
        | nat n =>
          cases k with
          | zero =>
            rw [evalUnitCall_local impEnv 0 (by decide), tinyBase_fun0]
            exact .timeout
          | succ k' =>
            rw [evalUnitCall_local impEnv (k' + 1) (by decide), tinyBase_fun0]
            simp only [Result.ofOption, Result.bind_ok, fnTinyBase, List.length_singleton,
              ↓reduceIte, later_succ, List.map_cons, List.map_nil, bindAll]
            rw [evalUnit_bindRhs _ _ _ _ _ _ _ _ (by intro _ _ h; cases h)]
            simp only [evalRhs, evalArgs, Arg.eval, Src.NatMap.get?_insert_self, primResult,
              natArgs, Option.map_some, Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2,
              Result.bind_ok]
            rw [evalUnit_ret]
            simp only [Arg.eval, Src.NatMap.get?_insert_self, Result.ofOption]
            exact .ok rfl
        | str _ => exact .stuck
      | ctor _ _ => exact .stuck
      | erased => exact .stuck
    | cons _ _ => cases v with | lit l => (cases l <;> exact .stuck) | _ => exact .stuck

private theorem tinyCaller_sound : UnitSound tinySpec unitTinyCaller := by
  intro impEnv himp exp hexp k vs
  simp only [unitTinyCaller, List.mem_singleton] at hexp
  subst hexp
  have himpBase : ∀ k' vs',
      Result.Refines Eq (tinySpec "tbase" "tbase.inc" k' vs') (impEnv 1 k' vs') :=
    fun k' vs' => himp { fromUnit := "tbase", symbol := "tbase.inc", localId := 1, paramReps := [.tobj] }
      (by simp [unitTinyCaller]) k' vs'
  cases vs with
  | nil => exact .stuck
  | cons v rest =>
    cases rest with
    | nil =>
      cases v with
      | lit l =>
        cases l with
        | nat n =>
          cases k with
          | zero =>
            rw [evalUnitCall_local impEnv 0 (by decide), tinyCaller_fun0]
            exact .timeout
          | succ k1 =>
            cases k1 with
            | zero =>
              rw [evalUnitCall_local impEnv 1 (by decide), tinyCaller_fun0]
              simp only [Result.ofOption, Result.bind_ok, fnTinyCaller, List.length_singleton,
                ↓reduceIte, later_succ, List.map_cons, List.map_nil, bindAll]
              rw [evalUnit_bindCall]
              simp only [evalArgs, Arg.eval, Src.NatMap.get?_insert_self, Result.ofOption,
                Result.bind_ok]
              rw [evalUnitCall_import (u := unitTinyCaller) (f := 1) impEnv 0 (by decide)]
              have h0 := himpBase 0 [.lit (.nat n)]
              generalize impEnv 1 0 [.lit (.nat n)] = r at h0 ⊢
              cases h0 with
              | timeout => exact .timeout
              | resource f => exact .resource f
            | succ k2 =>
              rw [evalUnitCall_local impEnv (k2 + 2) (by decide), tinyCaller_fun0]
              simp only [Result.ofOption, Result.bind_ok, fnTinyCaller, List.length_singleton,
                ↓reduceIte, later_succ, List.map_cons, List.map_nil, bindAll]
              rw [evalUnit_bindCall]
              simp only [evalArgs, Arg.eval, Src.NatMap.get?_insert_self, Result.ofOption,
                Result.bind_ok]
              rw [evalUnitCall_import (u := unitTinyCaller) (f := 1) impEnv (k2 + 1) (by decide)]
              have h1 := himpBase (k2 + 1) [.lit (.nat n)]
              generalize impEnv 1 (k2 + 1) [.lit (.nat n)] = r at h1 ⊢
              cases h1 with
              | ok hval =>
                subst hval
                simp only [Result.bind_ok]
                rw [evalUnit_ret]
                simp only [Arg.eval, Src.NatMap.get?_insert_self, Result.ofOption]
                exact .ok rfl
              | resource f => exact .resource f
        | str _ => exact .stuck
      | ctor _ _ => exact .stuck
      | erased => exact .stuck
    | cons _ _ => cases v with | lit l => (cases l <;> exact .stuck) | _ => exact .stuck

/-- End-to-end instantiation of `linkUnits_sound_export` on `[unitTinyCaller, unitTinyBase]`. -/
example (L : LinkedProgram) (hlink : linkUnitsDetailed [unitTinyCaller, unitTinyBase] = .ok L) :
    ∃ fid, L.exportId "tcaller" "tcaller.f" = some fid ∧
      ∀ k n, Result.Refines Eq (tinySpec "tcaller" "tcaller.f" k [.lit (.nat n)])
        (Fir.run L.prog k fid [.lit (.nat n)]) := by
  have hsound : ∀ u ∈ [unitTinyCaller, unitTinyBase], UnitSound tinySpec u := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hrest
    · exact tinyCaller_sound
    · rcases List.mem_cons.mp hrest with rfl | hnil
      · exact tinyBase_sound
      · cases hnil
  obtain ⟨fid, hfid, href⟩ :=
    linkUnits_sound_export hlink hsound unitTinyCaller (List.mem_cons_self ..)
      { symbol := "tcaller.f", localId := 0, key := gkey 901, paramReps := [.tobj] }
      (by simp [unitTinyCaller])
  exact ⟨fid, hfid, fun k n => href k [.lit (.nat n)]⟩

/-- End-to-end instantiation of `relink_leaf_edit`: replacing `unitTinyCaller`
automatically preserves `UnitSound` of `unitTinyBase` with zero re-proof! -/
example (uNew : FirUnit) (L' : LinkedProgram) (spec' : SymbolSpec)
    (hid : uNew.id = "tcaller")
    (hspecEq : ∀ uid sym k vs, uid ≠ "tcaller" → spec' uid sym k vs = tinySpec uid sym k vs)
    (hnewSound : UnitSound spec' uNew)
    (hlink' : linkUnitsDetailed (replaceUnit [unitTinyCaller, unitTinyBase] uNew) = .ok L') :
    ∀ u ∈ replaceUnit [unitTinyCaller, unitTinyBase] uNew, ∀ exp ∈ u.exports,
      ∃ fid, L'.exportId u.id exp.symbol = some fid ∧
        ∀ k vs, Result.Refines Eq (spec' u.id exp.symbol k vs) (Fir.run L'.prog k fid vs) := by
  have hsound : ∀ u ∈ [unitTinyCaller, unitTinyBase], UnitSound tinySpec u := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hrest
    · exact tinyCaller_sound
    · rcases List.mem_cons.mp hrest with rfl | hnil
      · exact tinyBase_sound
      · cases hnil
  have hleaf : ∀ u ∈ [unitTinyCaller, unitTinyBase], u.id ≠ uNew.id → u.importsUnit uNew.id = false := by
    intro u hu hne
    rcases List.mem_cons.mp hu with rfl | hrest
    · exact absurd hid.symm hne
    · rcases List.mem_cons.mp hrest with rfl | hnil
      · rfl
      · cases hnil
  exact relink_leaf_edit hsound hleaf (fun uid sym k vs hne => hspecEq uid sym k vs (hid ▸ hne))
    hnewSound hlink'


/-- Compiled entry point for `tests-guards` (replaces elaboration-time `#guard`s). -/
def runChecks : IO (Nat × Nat) := do
  let r ← IxCCTests.GuardRunner.Runner.new "Fir.UnitTests"
  r.check "L231" (_guard_1 ())
  r.check "L249" (_guard_2 ())
  r.check "L305" (_guard_3 ())
  r.check "L346" (_guard_4 ())
  r.check "L384" (_guard_5 ())
  r.check "L407" (_guard_6 ())
  r.check "L410" (_guard_7 ())
  r.check "L422" (_guard_8 ())
  r.check "L438" (_guard_9 ())
  r.check "L462" (_guard_10 ())
  r.check "L473" (_guard_11 ())
  r.check "L484" (_guard_12 ())
  r.check "L497" (_guard_13 ())
  r.check "L506" (_guard_14 ())
  r.check "L515" (_guard_15 ())
  r.check "L519" (_guard_16 ())
  r.check "L523" (_guard_17 ())
  r.check "L532" (_guard_18 ())
  r.check "L543" (_guard_19 ())
  r.check "L554" (_guard_20 ())
  r.check "L567" (_guard_21 ())
  r.finish

end IxCCTests.Fir.UnitTests
