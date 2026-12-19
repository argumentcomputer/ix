import IxCC.Recheck.Rc.Produce
import IxCC.Cfg.Rc.ArrayInline
import IxCC.Cfg.Rc.PtrEq
import IxCC.Cfg.Rc.Auto
import IxCC.Own.Plain.Live
import IxCC.Backend
import IxCC.Fir.Semantics
import IxCCTests.Exe.Session

/-! # End-to-End Native x86-64 `ptrEq` Shared-DAG O(1) Tests (`PtrEqNativeTest`)

Compiles recursive AST equality programs (`exprEq : Expr → Expr → Bool` 2-arg and
`exprEqFO : Mode → Expr → Expr → Bool` 3-arg) through BOTH certified plain-RC
(`Recheck.RcReplay.produceArrFir`) and certified counted-cells (`ArrayInline.lowerPublic ... true`
+ `Backend.compile`), executes natively on x86-64 Xeon via `TestShell.writeExe`, and checks:
1. O(1) short-circuiting on depth-45 shared DAGs (`2^45 ≈ 3.5e13` logical nodes) for both
   2-arg `exprEq` (`cmp rdi, rsi; je`) and 3-arg `exprEqFO` (`cmp rsi, rdx; je`);
2. Structural slow-path correctness on distinct-address equal trees and unequal trees,
   matching `Fir.run` exactly;
3. Owned-parameter fast-path release (`borrows := .leaf`, `ownedTaggedIdx = [0, 1]`):
   depth-45 O(1) fast path plus repeated-call zero-bump recycling in a tight 8 KiB arena. -/

set_option autoImplicit false

namespace IxCCTests.Array.PtrEqNativeTest

open IxCC IxCC.Cfg.Rc IxCCTests.Exe

private def kFalse : Key.CtorKey := .src 20
private def kTrue  : Key.CtorKey := .src 21
private def kLeaf  : Key.CtorKey := .src 22
private def kNode  : Key.CtorKey := .src 23
private def kMode0 : Key.CtorKey := .src 24
private def kMode1 : Key.CtorKey := .src 25

private def ctors : List Lam.CtorInfo :=
  [{ key := kFalse, tag := 0, arity := 0 },
   { key := kTrue,  tag := 1, arity := 0 },
   { key := kLeaf,  tag := 2, arity := 1 },
   { key := kNode,  tag := 3, arity := 2 },
   { key := kMode0, tag := 4, arity := 0 },
   { key := kMode1, tag := 5, arity := 0 }]

private def known : Lam.Known :=
  { boolFalse := some kFalse, boolTrue := some kTrue }

private def falseInfo : Fir.CtorInfo :=
  { key := kFalse, tag := 0, nobj := 0, nscalar := 0, fieldKinds := [] }

private def trueInfo : Fir.CtorInfo :=
  { key := kTrue, tag := 1, nobj := 0, nscalar := 0, fieldKinds := [] }

private def leafInfo : Fir.CtorInfo :=
  { key := kLeaf, tag := 2, nobj := 1, nscalar := 0, fieldKinds := [.shared] }

private def nodeInfo : Fir.CtorInfo :=
  { key := kNode, tag := 3, nobj := 2, nscalar := 0, fieldKinds := [.shared, .shared] }

private def mode0Info : Fir.CtorInfo :=
  { key := kMode0, tag := 4, nobj := 0, nscalar := 0, fieldKinds := [] }

private def mkFalse (z : Nat) : Fir.Code :=
  .bind z (.ctor falseInfo []) (.ret (.var z))

private def boolToNat (b : Nat) : Fir.Code :=
  .case b [.mk kTrue (.ret (.lit (.nat 1))), .mk kFalse (.ret (.lit (.nat 0)))] none

/-- 2-arg structural AST equality: `exprEq (a b : Expr) : Bool`. -/
private def exprEqFun (fid : Nat) : Fir.Fun :=
  let a := 0; let b := 1
  let x := 2; let y := 3; let eqxy := 4
  let al := 5; let ar := 6; let bl := 7; let br := 8; let eql := 9
  let rf1 := 10; let rf2 := 11; let rf3 := 12
  { key := .const fid [], params := [(a, .tobj), (b, .tobj)], vars := 13, joins := 0
    body :=
      .case a [
        .mk kLeaf (.bind x (.proj a kLeaf 0) (
          .case b [
            .mk kLeaf (.bind y (.proj b kLeaf 0) (
              .bind eqxy (.prim .natBeq [.var x, .var y]) (.ret (.var eqxy)))),
            .mk kNode (mkFalse rf1)
          ] none)),
        .mk kNode (.bind al (.proj a kNode 0) (.bind ar (.proj a kNode 1) (
          .case b [
            .mk kLeaf (mkFalse rf2),
            .mk kNode (.bind bl (.proj b kNode 0) (.bind br (.proj b kNode 1) (
              .bind eql (.call fid [.var al, .var bl]) (
                .case eql [
                  .mk kTrue (.tcall fid [.var ar, .var br]),
                  .mk kFalse (mkFalse rf3)
                ] none))))
          ] none)))
      ] none }

/-- 3-arg `Mode`-indexed structural AST equality: `exprEqFO (m : Mode) (a b : Expr) : Bool`. -/
private def exprEqFOFun (fid : Nat) : Fir.Fun :=
  let m := 0; let a := 1; let b := 2
  let x := 3; let y := 4; let eqxy := 5
  let al := 6; let ar := 7; let bl := 8; let br := 9; let eql := 10
  let rf1 := 11; let rf2 := 12; let rf3 := 13
  { key := .const fid [], params := [(m, .tobj), (a, .tobj), (b, .tobj)], vars := 14, joins := 0
    body :=
      .case a [
        .mk kLeaf (.bind x (.proj a kLeaf 0) (
          .case b [
            .mk kLeaf (.bind y (.proj b kLeaf 0) (
              .bind eqxy (.prim .natBeq [.var x, .var y]) (.ret (.var eqxy)))),
            .mk kNode (mkFalse rf1)
          ] none)),
        .mk kNode (.bind al (.proj a kNode 0) (.bind ar (.proj a kNode 1) (
          .case b [
            .mk kLeaf (mkFalse rf2),
            .mk kNode (.bind bl (.proj b kNode 0) (.bind br (.proj b kNode 1) (
              .bind eql (.call fid [.var m, .var al, .var bl]) (
                .case eql [
                  .mk kTrue (.tcall fid [.var m, .var ar, .var br]),
                  .mk kFalse (mkFalse rf3)
                ] none))))
          ] none)))
      ] none }

/-- Shared DAG builder: `mkDag n acc := if n == 0 then acc else mkDag (n - 1) (node acc acc)`. -/
private def mkDagFun (fid : Nat) : Fir.Fun :=
  let n := 0; let acc := 1; let isZ := 2; let n1 := 3; let next := 4
  { key := .const fid [], params := [(n, .tobj), (acc, .tobj)], vars := 5, joins := 0
    body :=
      .bind isZ (.prim .natBeq [.var n, .lit (.nat 0)]) (
        .case isZ [
          .mk kTrue (.ret (.var acc)),
          .mk kFalse (
            .bind n1 (.prim .natSub [.var n, .lit (.nat 1)]) (
              .bind next (.ctor nodeInfo [.var acc, .var acc]) (
                .tcall fid [.var n1, .var next])))
        ] none) }

/-- Unshared balanced binary tree builder (distinct heap cells for slow-path testing):
`mkTree n v := if n == 0 then leaf v else node (mkTree (n-1) v) (mkTree (n-1) v)`. -/
private def mkTreeFun (fid : Nat) : Fir.Fun :=
  let n := 0; let v := 1; let isZ := 2; let l := 3; let n1 := 4; let t1 := 5; let t2 := 6; let nd := 7
  { key := .const fid [], params := [(n, .tobj), (v, .tobj)], vars := 8, joins := 0
    body :=
      .bind isZ (.prim .natBeq [.var n, .lit (.nat 0)]) (
        .case isZ [
          .mk kTrue (.bind l (.ctor leafInfo [.var v]) (.ret (.var l))),
          .mk kFalse (
            .bind n1 (.prim .natSub [.var n, .lit (.nat 1)]) (
              .bind t1 (.call fid [.var n1, .var v]) (
                .bind t2 (.call fid [.var n1, .var v]) (
                  .bind nd (.ctor nodeInfo [.var t1, .var t2]) (.ret (.var nd))))))
        ] none) }

/-- Root 0: `dagEq2 n`: `let t := mkDag n (leaf 42); boolToNat (exprEq t t)`. -/
private def dagEq2Fun (fid mkDagId eq2Id : Nat) : Fir.Fun :=
  let n := 0; let l0 := 1; let t := 2; let r := 3
  { key := .const fid [], params := [(n, .tobj)], vars := 4, joins := 0
    body :=
      .bind l0 (.ctor leafInfo [.lit (.nat 42)]) (
        .bind t (.call mkDagId [.var n, .var l0]) (
          .bind r (.call eq2Id [.var t, .var t]) (boolToNat r))) }

/-- Root 1: `dagEq3 n`: `let t := mkDag n (leaf 42); boolToNat (exprEqFO m0 t t)`. -/
private def dagEq3Fun (fid mkDagId eq3Id : Nat) : Fir.Fun :=
  let n := 0; let l0 := 1; let t := 2; let m0 := 3; let r := 4
  { key := .const fid [], params := [(n, .tobj)], vars := 5, joins := 0
    body :=
      .bind l0 (.ctor leafInfo [.lit (.nat 42)]) (
        .bind t (.call mkDagId [.var n, .var l0]) (
          .bind m0 (.ctor mode0Info []) (
            .bind r (.call eq3Id [.var m0, .var t, .var t]) (boolToNat r)))) }

/-- Root 2: `treeCmp2 n v1 v2`: compares two freshly allocated (non-aliased) trees via `exprEq`.
Normalizes export params `v1`, `v2` through `natAdd _ 0` so `leaf`'s field keeps shape `.nat`. -/
private def treeCmp2Fun (fid mkTreeId eq2Id : Nat) : Fir.Fun :=
  let n := 0; let v1 := 1; let v2 := 2; let w1 := 3; let w2 := 4
  let t1 := 5; let t2 := 6; let r := 7
  { key := .const fid [], params := [(n, .tobj), (v1, .tobj), (v2, .tobj)], vars := 8, joins := 0
    body :=
      .bind w1 (.prim .natAdd [.var v1, .lit (.nat 0)]) (
        .bind w2 (.prim .natAdd [.var v2, .lit (.nat 0)]) (
          .bind t1 (.call mkTreeId [.var n, .var w1]) (
            .bind t2 (.call mkTreeId [.var n, .var w2]) (
              .bind r (.call eq2Id [.var t1, .var t2]) (boolToNat r))))) }

/-- Root 3: `treeCmp3 n v1 v2`: compares two freshly allocated (non-aliased) trees via `exprEqFO`. -/
private def treeCmp3Fun (fid mkTreeId eq3Id : Nat) : Fir.Fun :=
  let n := 0; let v1 := 1; let v2 := 2; let w1 := 3; let w2 := 4
  let t1 := 5; let t2 := 6; let m0 := 7; let r := 8
  { key := .const fid [], params := [(n, .tobj), (v1, .tobj), (v2, .tobj)], vars := 9, joins := 0
    body :=
      .bind w1 (.prim .natAdd [.var v1, .lit (.nat 0)]) (
        .bind w2 (.prim .natAdd [.var v2, .lit (.nat 0)]) (
          .bind t1 (.call mkTreeId [.var n, .var w1]) (
            .bind t2 (.call mkTreeId [.var n, .var w2]) (
              .bind m0 (.ctor mode0Info []) (
                .bind r (.call eq3Id [.var m0, .var t1, .var t2]) (boolToNat r)))))) }

/-- Root 4: `backedgeDag2 n`: wraps a depth-`n` shared DAG inside TWO DISTINCT outer `node`
cells (`node (leaf 7) dag` vs `node (leaf 7) dag`). Entry `a == b` is FALSE (different root
addresses), left leaf matches structurally, and the self-tail backedge `exprEq dag dag` MUST hit
the Block `1` loop-header `PtrEq` guard in O(1)! -/
private def backedgeDag2Fun (fid mkDagId eq2Id : Nat) : Fir.Fun :=
  let n := 0; let l0 := 1; let dag := 2; let lf1 := 3; let lf2 := 4
  let t1 := 5; let t2 := 6; let r := 7
  { key := .const fid [], params := [(n, .tobj)], vars := 8, joins := 0
    body :=
      .bind l0 (.ctor leafInfo [.lit (.nat 42)]) (
        .bind dag (.call mkDagId [.var n, .var l0]) (
          .bind lf1 (.ctor leafInfo [.lit (.nat 7)]) (
            .bind lf2 (.ctor leafInfo [.lit (.nat 7)]) (
              .bind t1 (.ctor nodeInfo [.var lf1, .var dag]) (
                .bind t2 (.ctor nodeInfo [.var lf2, .var dag]) (
                  .bind r (.call eq2Id [.var t1, .var t2]) (boolToNat r))))))) }

/-- Root 5: `backedgeDag3 n`: same backedge-only shared DAG test for 3-arg `exprEqFO`. -/
private def backedgeDag3Fun (fid mkDagId eq3Id : Nat) : Fir.Fun :=
  let n := 0; let l0 := 1; let dag := 2; let lf1 := 3; let lf2 := 4
  let t1 := 5; let t2 := 6; let m0 := 7; let r := 8
  { key := .const fid [], params := [(n, .tobj)], vars := 9, joins := 0
    body :=
      .bind l0 (.ctor leafInfo [.lit (.nat 42)]) (
        .bind dag (.call mkDagId [.var n, .var l0]) (
          .bind lf1 (.ctor leafInfo [.lit (.nat 7)]) (
            .bind lf2 (.ctor leafInfo [.lit (.nat 7)]) (
              .bind t1 (.ctor nodeInfo [.var lf1, .var dag]) (
                .bind t2 (.ctor nodeInfo [.var lf2, .var dag]) (
                  .bind m0 (.ctor mode0Info []) (
                    .bind r (.call eq3Id [.var m0, .var t1, .var t2]) (boolToNat r)))))))) }

private def ptreqProg : Fir.Program :=
  let funs :=
    [dagEq2Fun 0 6 8, dagEq3Fun 1 6 9, treeCmp2Fun 2 7 8, treeCmp3Fun 3 7 9,
     backedgeDag2Fun 4 6 8, backedgeDag3Fun 5 6 9,
     mkDagFun 6, mkTreeFun 7, exprEqFun 8, exprEqFOFun 9]
  { funs := Src.NatMap.ofList (funs.zipIdx.map fun (fd, i) => (i, fd))
    size := funs.length
    exports := [0, 1, 2, 3, 4, 5]
    ctors
    known }

private def rootNames : List String :=
  ["dagEq2", "dagEq3", "treeCmp2", "treeCmp3", "backedgeDag2", "backedgeDag3"]

private def mem : TestShell.Mem := { stack := 65536, region := 262144 }
private def regionSize : Nat := 262144
private def testBudget : Nat := 65536 - 4096

private def require (cnt : IO.Ref Nat) (c : Bool) (label : String) : IO Unit := do
  cnt.modify (· + 1)
  unless c do throw (IO.userError s!"FAIL PtrEqNativeTest: {label}")

private def initArena (s : Session.Session) (cnt : IO.Ref Nat) (cap : Nat := 131072) : IO Nat := do
  Session.writeWord s (Int.toNat (mem.base + 64 - 48)) testBudget
  let (rax, _, ok) ← Session.call s 0 [mem.base, regionSize, testBudget]
  require cnt (ok && rax == 0) "cx_init succeeds"
  let start := (← Session.readWord s (Int.toNat (mem.base + 64 - 40))).toNat
  require cnt (start % 64 == 0 && start + cap ≤ mem.base + regionSize) "arena aligned"
  Session.writeWord s (Int.toNat (mem.base + 64 - 32)) (start + cap)
  pure start

private def curBump (s : Session.Session) : IO Nat :=
  return (← Session.readWord s (Int.toNat (mem.base + 64 - 40))).toNat

private def callNat (s : Session.Session) (cnt : IO.Ref Nat) (fnIdx : Nat) (args : List Nat)
    (expected : Nat) (label : String) : IO Unit := do
  let (rax, rdx, ok) ← Session.call s fnIdx (mem.base :: args)
  require cnt ok s!"{label}: callee-saved/rsp preserved"
  require cnt (rax == 0) s!"{label}: status 0 (got {rax})"
  require cnt (rdx.toNat % 2 == 1) s!"{label}: tagged Nat result (got word {rdx})"
  require cnt (rdx.toNat / 2 == expected) s!"{label}: got {rdx.toNat / 2}, expected {expected}"

private def runNativeSuite (exePath : System.FilePath) (label : String)
    (checkRecycle : Bool := false) : IO Nat := do
  Session.withSession exePath (seconds := some 15) fun s => do
    let cnt ← IO.mkRef 0
    require cnt mem.ok s!"{label}: guarded native stack & region"
    let _ ← initArena s cnt

    -- Verify Fir.run agrees on small structural cases.
    let expectFir (fn : Nat) (args : List Nat) (exp : Nat) : IO Unit := do
      match Fir.run ptreqProg 50000 fn (args.map fun n => .lit (.nat n)) with
      | .ok (.lit (.nat v)) =>
        require cnt (v == exp) s!"{label}: Fir.run fn={fn} args={args} == {exp}"
      | other =>
        throw (IO.userError s!"FAIL PtrEqNativeTest: Fir.run unexpected {repr other}")
    expectFir 0 [6] 1
    expectFir 1 [6] 1
    expectFir 2 [5, 42, 42] 1
    expectFir 2 [5, 42, 99] 0
    expectFir 3 [5, 42, 42] 1
    expectFir 3 [5, 42, 99] 0
    expectFir 4 [6] 1
    expectFir 5 [6] 1

    -- Slow-path structural equal & unequal trees (distinct heap cells).
    callNat s cnt 4 [5, 42, 42] 1 s!"{label}: treeCmp2(5, 42, 42) == 1"
    callNat s cnt 4 [5, 42, 99] 0 s!"{label}: treeCmp2(5, 42, 99) == 0"
    callNat s cnt 5 [5, 42, 42] 1 s!"{label}: treeCmp3(5, 42, 42) == 1"
    callNat s cnt 5 [5, 42, 99] 0 s!"{label}: treeCmp3(5, 42, 99) == 0"

    -- O(1) ptrEq short-circuit on depth-45 shared DAGs (2^45 ≈ 3.5e13 unfolded nodes!),
    -- covering BOTH direct entry (`dagEq2`/`dagEq3`) AND self-tail backedge (`backedgeDag2`/`backedgeDag3`)!
    let t0 ← IO.monoMsNow
    callNat s cnt 2 [45] 1 s!"{label}: dagEq2(45) == 1 (2^45 shared DAG entry)"
    callNat s cnt 3 [45] 1 s!"{label}: dagEq3(45) == 1 (2^45 shared DAG entry)"
    callNat s cnt 6 [45] 1 s!"{label}: backedgeDag2(45) == 1 (2^45 shared DAG self-tail backedge)"
    callNat s cnt 7 [45] 1 s!"{label}: backedgeDag3(45) == 1 (2^45 shared DAG self-tail backedge)"
    let elapsedMs := (← IO.monoMsNow) - t0
    require cnt (elapsedMs < 2000) s!"{label}: depth-45 shared DAG (entry + backedge) O(1) elapsed={elapsedMs}ms"

    if checkRecycle then
      -- Tight 8 KiB arena: 40 repeated depth-45 calls (entry + backedge) must recycle all cells with zero bump growth.
      let _ ← initArena s cnt 8192
      callNat s cnt 2 [45] 1 s!"{label}: recycle warmup dagEq2(45)"
      callNat s cnt 6 [45] 1 s!"{label}: recycle warmup backedgeDag2(45)"
      let bumpAfterWarmup ← curBump s
      for _ in List.range 40 do
        callNat s cnt 2 [45] 1 s!"{label}: recycle iter dagEq2(45)"
        callNat s cnt 3 [45] 1 s!"{label}: recycle iter dagEq3(45)"
        callNat s cnt 6 [45] 1 s!"{label}: recycle iter backedgeDag2(45)"
        callNat s cnt 7 [45] 1 s!"{label}: recycle iter backedgeDag3(45)"
      let bumpFinal ← curBump s
      require cnt (bumpFinal == bumpAfterWarmup)
        s!"{label}: zero bump growth across 160 depth-45 calls ({bumpAfterWarmup} -> {bumpFinal})"

    cnt.get

private def compileLoweredObj (fir : Fir.Program) (names : List String)
    (natCells : Bool) : IO ByteArray := do
  let bodies := Own.Plain.Live.liveMap fir natCells
  let some P := generate fir bodies
    | throw (IO.userError "FAIL PtrEqNativeTest: Cfg.Rc.generate failed")
  let lowered ← match ArrayInline.lowerPublic { names } fir bodies P .leaf .leaf {} natCells {} with
    | .ok l => pure l
    | .error e => throw (IO.userError s!"FAIL PtrEqNativeTest: lowerPublic(natCells={natCells}): {e}")
  match Backend.compile lowered.runtime.program
      { provenance := .ixir1Policy (Ixon.Address.replicate 0x57) 1 1 } with
  | .ok art => pure art.object
  | .error e => throw (IO.userError s!"FAIL PtrEqNativeTest: Backend.compile(natCells={natCells}): {e}")

private def kLeaf0 : Key.CtorKey := .src 26
private def kLeaf1 : Key.CtorKey := .src 27
private def kWrap  : Key.CtorKey := .src 28

private def treeCtors : List Lam.CtorInfo :=
  [{ key := kFalse, tag := 0, arity := 0 },
   { key := kTrue,  tag := 1, arity := 0 },
   { key := kLeaf0, tag := 2, arity := 0 },
   { key := kLeaf1, tag := 3, arity := 0 },
   { key := kWrap,  tag := 4, arity := 1 },
   { key := kNode,  tag := 5, arity := 2 },
   { key := kMode0, tag := 6, arity := 0 },
   { key := kMode1, tag := 7, arity := 0 }]

private def leaf0Info : Fir.CtorInfo :=
  { key := kLeaf0, tag := 2, nobj := 0, nscalar := 0, fieldKinds := [] }

private def leaf1Info : Fir.CtorInfo :=
  { key := kLeaf1, tag := 3, nobj := 0, nscalar := 0, fieldKinds := [] }

private def wrapInfo : Fir.CtorInfo :=
  { key := kWrap, tag := 4, nobj := 1, nscalar := 0, fieldKinds := [.shared] }

private def treeNodeInfo : Fir.CtorInfo :=
  { key := kNode, tag := 5, nobj := 2, nscalar := 0, fieldKinds := [.shared, .shared] }

private def treeMode0Info : Fir.CtorInfo :=
  { key := kMode0, tag := 6, nobj := 0, nscalar := 0, fieldKinds := [] }

private def mkTrue (z : Nat) : Fir.Code :=
  .bind z (.ctor trueInfo []) (.ret (.var z))

/-- 2-arg structural equality on `Tree := leaf0 | leaf1 | wrap Tree | node Tree Tree`. -/
private def treeEqFun (fid : Nat) : Fir.Fun :=
  let a := 0; let b := 1
  let al := 2; let ar := 3; let bl := 4; let br := 5; let eql := 6
  let aw := 16; let bw := 17
  let r1 := 7; let r2 := 8; let r3 := 9; let r4 := 10; let r5 := 11; let r6 := 12; let r7 := 13
  let r8 := 14; let r9 := 15; let r10 := 18; let r11 := 19; let r12 := 20; let r13 := 21
  let r14 := 22; let r15 := 23
  { key := .const fid [], params := [(a, .tobj), (b, .tobj)], vars := 24, joins := 0
    body :=
      .case a [
        .mk kLeaf0 (.case b [.mk kLeaf0 (mkTrue r1), .mk kLeaf1 (mkFalse r2),
          .mk kWrap (mkFalse r10), .mk kNode (mkFalse r3)] none),
        .mk kLeaf1 (.case b [.mk kLeaf0 (mkFalse r4), .mk kLeaf1 (mkTrue r5),
          .mk kWrap (mkFalse r11), .mk kNode (mkFalse r6)] none),
        .mk kWrap (.bind aw (.proj a kWrap 0) (
          .case b [
            .mk kLeaf0 (mkFalse r12),
            .mk kLeaf1 (mkFalse r13),
            .mk kWrap (.bind bw (.proj b kWrap 0) (.tcall fid [.var aw, .var bw])),
            .mk kNode (mkFalse r14)
          ] none)),
        .mk kNode (.bind al (.proj a kNode 0) (.bind ar (.proj a kNode 1) (
          .case b [
            .mk kLeaf0 (mkFalse r7),
            .mk kLeaf1 (mkFalse r8),
            .mk kWrap (mkFalse r15),
            .mk kNode (.bind bl (.proj b kNode 0) (.bind br (.proj b kNode 1) (
              .bind eql (.call fid [.var al, .var bl]) (
                .case eql [
                  .mk kTrue (.tcall fid [.var ar, .var br]),
                  .mk kFalse (mkFalse r9)
                ] none))))
          ] none)))
      ] none }

/-- 3-arg `Mode`-indexed structural equality on `Tree`. -/
private def treeEqFOFun (fid : Nat) : Fir.Fun :=
  let m := 0; let a := 1; let b := 2
  let al := 3; let ar := 4; let bl := 5; let br := 6; let eql := 7
  let aw := 17; let bw := 18
  let r1 := 8; let r2 := 9; let r3 := 10; let r4 := 11; let r5 := 12; let r6 := 13; let r7 := 14
  let r8 := 15; let r9 := 16; let r10 := 19; let r11 := 20; let r12 := 21; let r13 := 22
  let r14 := 23; let r15 := 24
  { key := .const fid [], params := [(m, .tobj), (a, .tobj), (b, .tobj)], vars := 25, joins := 0
    body :=
      .case a [
        .mk kLeaf0 (.case b [.mk kLeaf0 (mkTrue r1), .mk kLeaf1 (mkFalse r2),
          .mk kWrap (mkFalse r10), .mk kNode (mkFalse r3)] none),
        .mk kLeaf1 (.case b [.mk kLeaf0 (mkFalse r4), .mk kLeaf1 (mkTrue r5),
          .mk kWrap (mkFalse r11), .mk kNode (mkFalse r6)] none),
        .mk kWrap (.bind aw (.proj a kWrap 0) (
          .case b [
            .mk kLeaf0 (mkFalse r12),
            .mk kLeaf1 (mkFalse r13),
            .mk kWrap (.bind bw (.proj b kWrap 0) (.tcall fid [.var m, .var aw, .var bw])),
            .mk kNode (mkFalse r14)
          ] none)),
        .mk kNode (.bind al (.proj a kNode 0) (.bind ar (.proj a kNode 1) (
          .case b [
            .mk kLeaf0 (mkFalse r7),
            .mk kLeaf1 (mkFalse r8),
            .mk kWrap (mkFalse r15),
            .mk kNode (.bind bl (.proj b kNode 0) (.bind br (.proj b kNode 1) (
              .bind eql (.call fid [.var m, .var al, .var bl]) (
                .case eql [
                  .mk kTrue (.tcall fid [.var m, .var ar, .var br]),
                  .mk kFalse (mkFalse r9)
                ] none))))
          ] none)))
      ] none }

private def chainDag (curVar : Nat) : Nat → (Nat → Fir.Code) → Fir.Code
  | 0, k => k curVar
  | d + 1, k =>
    let nxt := curVar + 1
    .bind nxt (.ctor treeNodeInfo [.var curVar, .var curVar]) (chainDag nxt d k)

/-- Counted-cells-clean (`slow := {}`) depth-45 shared-DAG + non-aliased tree program. -/
private def treeCellsProg : Fir.Program :=
  let depth := 45
  let dag2 : Fir.Fun :=
    { key := .const 0 [], params := [], vars := depth + 5, joins := 0
      body := .bind 0 (.ctor leaf0Info []) (
        .bind 1 (.ctor wrapInfo [.var 0]) (
          chainDag 1 depth fun t =>
            .bind (t + 1) (.call 6 [.var t, .var t]) (boolToNat (t + 1)))) }
  let dag3 : Fir.Fun :=
    { key := .const 1 [], params := [], vars := depth + 6, joins := 0
      body := .bind 0 (.ctor leaf0Info []) (
        .bind 1 (.ctor wrapInfo [.var 0]) (
          chainDag 1 depth fun t =>
            .bind (t + 1) (.ctor treeMode0Info []) (
              .bind (t + 2) (.call 7 [.var (t + 1), .var t, .var t]) (boolToNat (t + 2))))) }
  -- Non-aliased equal trees of depth 3 (distinct heap allocations).
  let eqDiffAddr : Fir.Fun :=
    { key := .const 2 [], params := [], vars := 20, joins := 0
      body :=
        .bind 0 (.ctor leaf0Info []) (
        .bind 1 (.ctor leaf1Info []) (
        .bind 2 (.ctor treeNodeInfo [.var 0, .var 1]) (
        .bind 3 (.ctor treeNodeInfo [.var 2, .var 2]) (
        .bind 4 (.ctor leaf0Info []) (
        .bind 5 (.ctor leaf1Info []) (
        .bind 6 (.ctor treeNodeInfo [.var 4, .var 5]) (
        .bind 7 (.ctor treeNodeInfo [.var 6, .var 6]) (
        .bind 8 (.call 6 [.var 3, .var 7]) (boolToNat 8))))))))) }
  -- Unequal trees (differing leaf).
  let neqTrees : Fir.Fun :=
    { key := .const 3 [], params := [], vars := 20, joins := 0
      body :=
        .bind 0 (.ctor leaf0Info []) (
        .bind 1 (.ctor leaf1Info []) (
        .bind 2 (.ctor treeNodeInfo [.var 0, .var 1]) (
        .bind 3 (.ctor treeNodeInfo [.var 2, .var 2]) (
        .bind 4 (.ctor leaf0Info []) (
        .bind 5 (.ctor leaf0Info []) (
        .bind 6 (.ctor treeNodeInfo [.var 4, .var 5]) (
        .bind 7 (.ctor treeNodeInfo [.var 6, .var 6]) (
        .bind 8 (.ctor treeMode0Info []) (
        .bind 9 (.call 7 [.var 8, .var 3, .var 7]) (boolToNat 9)))))))))) }
  -- Backedge-only depth-45 shared DAG: distinct outer nodes so entry a == b is FALSE,
  -- left child matches structurally, and self-tail backedge hits Block 1 O(1) guard!
  let backedgeDag2 : Fir.Fun :=
    { key := .const 4 [], params := [], vars := depth + 10, joins := 0
      body := .bind 0 (.ctor leaf0Info []) (
        .bind 1 (.ctor wrapInfo [.var 0]) (
          chainDag 1 depth fun dag =>
            .bind (dag + 1) (.ctor leaf1Info []) (
            .bind (dag + 2) (.ctor wrapInfo [.var (dag + 1)]) (
            .bind (dag + 3) (.ctor wrapInfo [.var (dag + 1)]) (
            .bind (dag + 4) (.ctor treeNodeInfo [.var (dag + 2), .var dag]) (
            .bind (dag + 5) (.ctor treeNodeInfo [.var (dag + 3), .var dag]) (
            .bind (dag + 6) (.call 6 [.var (dag + 4), .var (dag + 5)]) (boolToNat (dag + 6))))))))) }
  let backedgeDag3 : Fir.Fun :=
    { key := .const 5 [], params := [], vars := depth + 12, joins := 0
      body := .bind 0 (.ctor leaf0Info []) (
        .bind 1 (.ctor wrapInfo [.var 0]) (
          chainDag 1 depth fun dag =>
            .bind (dag + 1) (.ctor leaf1Info []) (
            .bind (dag + 2) (.ctor wrapInfo [.var (dag + 1)]) (
            .bind (dag + 3) (.ctor wrapInfo [.var (dag + 1)]) (
            .bind (dag + 4) (.ctor treeNodeInfo [.var (dag + 2), .var dag]) (
            .bind (dag + 5) (.ctor treeNodeInfo [.var (dag + 3), .var dag]) (
            .bind (dag + 6) (.ctor treeMode0Info []) (
            .bind (dag + 7) (.call 7 [.var (dag + 6), .var (dag + 4), .var (dag + 5)])
              (boolToNat (dag + 7)))))))))) }
  let funs := [dag2, dag3, eqDiffAddr, neqTrees, backedgeDag2, backedgeDag3, treeEqFun 6, treeEqFOFun 7]
  { funs := Src.NatMap.ofList (funs.zipIdx.map fun (fd, i) => (i, fd))
    size := funs.length
    exports := [0, 1, 2, 3, 4, 5]
    ctors := treeCtors
    known }

private def treeRootNames : List String :=
  ["dag2", "dag3", "eqDiffAddr", "neqTrees", "backedgeDag2", "backedgeDag3"]

private def runCellsTreeSuite (exePath : System.FilePath) (label : String) : IO Nat := do
  Session.withSession exePath (seconds := some 15) fun s => do
    let cnt ← IO.mkRef 0
    require cnt mem.ok s!"{label}: guarded native stack & region"
    let _ ← initArena s cnt
    -- Distinct-address slow-path equal & unequal trees.
    callNat s cnt 4 [] 1 s!"{label}: eqDiffAddr() == 1"
    callNat s cnt 5 [] 0 s!"{label}: neqTrees() == 0"
    -- Depth-45 shared DAG O(1) fast path (2^45 logical nodes!) — BOTH entry AND self-tail backedge!
    let t0 ← IO.monoMsNow
    callNat s cnt 2 [] 1 s!"{label}: dag2() [depth=45 entry] == 1"
    callNat s cnt 3 [] 1 s!"{label}: dag3() [depth=45 entry] == 1"
    callNat s cnt 6 [] 1 s!"{label}: backedgeDag2() [depth=45 self-tail backedge] == 1"
    callNat s cnt 7 [] 1 s!"{label}: backedgeDag3() [depth=45 self-tail backedge] == 1"
    let elapsedMs := (← IO.monoMsNow) - t0
    require cnt (elapsedMs < 2000) s!"{label}: depth-45 shared DAG (entry + backedge) O(1) elapsed={elapsedMs}ms"
    -- Tight 8 KiB arena: 40 repeated depth-45 calls must recycle all cells with zero bump growth.
    let _ ← initArena s cnt 8192
    callNat s cnt 2 [] 1 s!"{label}: recycle warmup dag2()"
    callNat s cnt 6 [] 1 s!"{label}: recycle warmup backedgeDag2()"
    let bumpAfterWarmup ← curBump s
    for _ in List.range 40 do
      callNat s cnt 2 [] 1 s!"{label}: recycle iter dag2()"
      callNat s cnt 3 [] 1 s!"{label}: recycle iter dag3()"
      callNat s cnt 6 [] 1 s!"{label}: recycle iter backedgeDag2()"
      callNat s cnt 7 [] 1 s!"{label}: recycle iter backedgeDag3()"
    let bumpFinal ← curBump s
    require cnt (bumpFinal == bumpAfterWarmup)
      s!"{label}: zero bump growth across 160 owned depth-45 calls ({bumpAfterWarmup} -> {bumpFinal})"
    cnt.get

def run (logs : System.FilePath) : IO Nat := do
  IO.FS.createDirAll logs
  let exportSyms := "cx_init" :: "cx_drop" :: rootNames.map (fun n => s!"cx_{n}")
  let treeExportSyms := "cx_init" :: "cx_drop" :: treeRootNames.map (fun n => s!"cx_{n}")
  let mut total := 0

  -- 1. Plain-RC borrowed certified pipeline (`produceArrFir`, `ownedTaggedIdx = []`).
  let (_, art) ← match Recheck.RcReplay.produceArrFir { names := rootNames } ptreqProg with
    | .ok r => pure r
    | .error e => throw (IO.userError s!"FAIL PtrEqNativeTest: produceArrFir: {e.render}")
  let exePlain := logs / "ptreq-plain-rc"
  match TestShell.writeExe mem exportSyms art.backend.object with
  | .error err => throw (IO.userError s!"FAIL PtrEqNativeTest: writeExe(plain-RC): {err}")
  | .ok bytes =>
    IO.FS.writeBinFile exePlain bytes
    IO.setAccessRights exePlain { user := { read := true, write := true, execution := true } }
  total := total + (← runNativeSuite exePlain "plain-RC borrowed" (checkRecycle := true))

  -- 2. Plain-RC owned (`borrows := .leaf`, `ownedTaggedIdx = [0, 1]` / `[1, 2]`).
  let objPlainOwned ← compileLoweredObj ptreqProg rootNames (natCells := false)
  let exePlainOwned := logs / "ptreq-plain-owned"
  match TestShell.writeExe mem exportSyms objPlainOwned with
  | .error err => throw (IO.userError s!"FAIL PtrEqNativeTest: writeExe(plain-owned): {err}")
  | .ok bytes =>
    IO.FS.writeBinFile exePlainOwned bytes
    IO.setAccessRights exePlainOwned { user := { read := true, write := true, execution := true } }
  total := total + (← runNativeSuite exePlainOwned "plain-RC owned" (checkRecycle := true))

  -- 3. Counted-cells owned (`natCells := true`, `CellsProduce` path, depth-45 shared DAGs).
  let objCells ← compileLoweredObj treeCellsProg treeRootNames (natCells := true)
  let exeCells := logs / "ptreq-cells-owned"
  match TestShell.writeExe mem treeExportSyms objCells with
  | .error err => throw (IO.userError s!"FAIL PtrEqNativeTest: writeExe(cells-owned): {err}")
  | .ok bytes =>
    IO.FS.writeBinFile exeCells bytes
    IO.setAccessRights exeCells { user := { read := true, write := true, execution := true } }
  total := total + (← runCellsTreeSuite exeCells "nat-cells owned")

  -- 4. PtrEq-v2 `.any`-shaped `exprEq` via `entryCaseWordInj` (certified `produceArrFir`, depth-45 DAG).
  let anyWrapFun : Fir.Fun :=
    { key := .const 10 [], params := [(0, .tobj), (1, .tobj)], vars := 3, joins := 0
      body := .bind 2 (.call 8 [.var 0, .var 1]) (boolToNat 2) }
  let anyPtreqProg : Fir.Program :=
    { ptreqProg with
      funs := ptreqProg.funs.insert 10 anyWrapFun
      size := 11
      exports := [0, 1, 2, 3, 4, 5, 10] }
  let anyCert := (ArrayNative.verifiedArrLayout anyPtreqProg).cert
  unless (anyCert.fn 8).var 0 == .any && (anyCert.fn 8).var 1 == .any do
    throw (IO.userError "FAIL PtrEqNativeTest: expected .any params on fid 8 in anyPtreqProg")
  let (_, anyArt) ← match Recheck.RcReplay.produceArrFir
      { names := rootNames ++ ["anyWrap"] } anyPtreqProg with
    | .ok r => pure r
    | .error e => throw (IO.userError s!"FAIL PtrEqNativeTest: produceArrFir(v2 .any): {e.render}")
  let exeAny := logs / "ptreq-v2-any"
  match TestShell.writeExe mem (exportSyms ++ ["cx_anyWrap"]) anyArt.backend.object with
  | .error err => throw (IO.userError s!"FAIL PtrEqNativeTest: writeExe(v2 .any): {err}")
  | .ok bytes =>
    IO.FS.writeBinFile exeAny bytes
    IO.setAccessRights exeAny { user := { read := true, write := true, execution := true } }
  total := total + (← runNativeSuite exeAny "v2 .any-params (entryCaseWordInj)" (checkRecycle := true))

  IO.println s!"PASS PtrEqNativeTest: {total} native Xeon assertions (plain-RC borrowed/owned + nat-cells owned + v2 .any entryCaseWordInj, depth-45 O(1) shared DAGs)"
  pure total

end IxCCTests.Array.PtrEqNativeTest
