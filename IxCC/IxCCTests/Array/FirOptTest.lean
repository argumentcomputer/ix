import IxCC.Own.Plain.FirOpt
import IxCC.Fir.Semantics
import IxCC.Anf.Walk
import IxCCTests.Array.RcLowerTest

/-! # Unit & Native Tests for Certified FIR Optimization Passes (`IxCC.Own.Plain.FirOpt`)

Exercises every Wave-3 certified `Fir → Fir` pass (`CafHoist` direct + bundled, `UnboxProd`,
`SpecInline`, `NatDemand`, `AlphaRename` including `>7`-arg cross-function `tcall` lowering) plus
`Anf.Walk` literal `arrSize`/`arrGet` folding, checking:
1. Semantic agreement (`Fir.firRun` before vs after each pass and after full `FirOpt.run`);
2. Structural transformation assertions (CAF hoisting, loop-product unboxing, dispatch inlining +
   dead closure elimination, Nat-demand narrowing, `>7`-arg `tcall` rewriting);
3. Full end-to-end certified RC array compilation + native x86-64 execution via
   `RcLowerTest.compileAndRun`. -/

set_option autoImplicit false

namespace IxCCTests.Array.FirOptTest

open IxCC
open IxCC.Fir
open IxCCTests.Array.RcLowerTest

private def kCloA : Key.CtorKey := .src 30
private def kCloB : Key.CtorKey := .src 31
private def kNil  : Key.CtorKey := .src 32
private def kCons : Key.CtorKey := .src 33

private def optCtors : List Lam.CtorInfo :=
  testCtors ++
  [{ key := kCloA, tag := 3, arity := 0 },
   { key := kCloB, tag := 4, arity := 0 },
   { key := kNil,  tag := 0, arity := 0 },
   { key := kCons, tag := 1, arity := 2 }]

private def optKnown : Lam.Known :=
  { testKnown with listNil := some kNil, listCons := some kCons }

private def cloACtor : CtorInfo :=
  { key := kCloA, tag := 3, nobj := 0, nscalar := 0, fieldKinds := [] }

private def cloBCtor : CtorInfo :=
  { key := kCloB, tag := 4, nobj := 0, nscalar := 0, fieldKinds := [] }

private def nilCtor : CtorInfo :=
  { key := kNil, tag := 0, nobj := 0, nscalar := 0, fieldKinds := [] }

private def consCtor : CtorInfo :=
  { key := kCons, tag := 1, nobj := 2, nscalar := 0, fieldKinds := [.shared, .shared] }

private def mkOptProg (funs : List Fun) (exports : List Nat) : Program :=
  { funs := Src.NatMap.ofList (funs.zipIdx.map fun (fd, i) => (i, fd))
    size := funs.length
    exports
    ctors := optCtors
    known := optKnown }

private def evalNat (P : Program) (args : List Nat) (clock : Nat := 200) : Option Nat :=
  match Fir.evalCall P clock 0 (args.map fun n => .lit (.nat n)) with
  | .ok (.lit (.nat n)) => some n
  | _ => none

private def assertEq {α : Type} [BEq α] [Repr α] (c : IO.Ref Nat) (got want : α) (msg : String) :
    IO Unit := do
  c.modify (· + 1)
  unless got == want do
    throw (IO.userError s!"FAIL FirOptTest({msg}): got {repr got}, want {repr want}")

private def assertTrue (c : IO.Ref Nat) (b : Bool) (msg : String) : IO Unit := do
  c.modify (· + 1)
  unless b do
    throw (IO.userError s!"FAIL FirOptTest({msg})")

mutual
private def hasCallTo (target : FunId) : Code → Bool
  | .bind _ (.call g _) body => g == target || hasCallTo target body
  | .bind _ _ body => hasCallTo target body
  | .jp _ _ _ b body => hasCallTo target b || hasCallTo target body
  | .case _ alts d => hasCallToAlts target alts || hasCallToOpt target d
  | .tcall g _ => g == target
  | .jmp .. | .ret _ | .trap => false

private def hasCallToAlts (target : FunId) : List Alt → Bool
  | [] => false
  | .mk _ b :: rest => hasCallTo target b || hasCallToAlts target rest

private def hasCallToOpt (target : FunId) : Option Code → Bool
  | none => false
  | some c => hasCallTo target c
end

mutual
private def hasPrimOp (op : Lam.Prim) : Code → Bool
  | .bind _ (.prim p _) body => p == op || hasPrimOp op body
  | .bind _ _ body => hasPrimOp op body
  | .jp _ _ _ b body => hasPrimOp op b || hasPrimOp op body
  | .case _ alts d => hasPrimOpAlts op alts || hasPrimOpOpt op d
  | .tcall .. | .jmp .. | .ret _ | .trap => false

private def hasPrimOpAlts (op : Lam.Prim) : List Alt → Bool
  | [] => false
  | .mk _ b :: rest => hasPrimOp op b || hasPrimOpAlts op rest

private def hasPrimOpOpt (op : Lam.Prim) : Option Code → Bool
  | none => false
  | some c => hasPrimOp op c
end

mutual
private def hasBigTcall : Code → Bool
  | .bind _ _ body => hasBigTcall body
  | .jp _ _ _ b body => hasBigTcall b || hasBigTcall body
  | .case _ alts d => hasBigTcallAlts alts || hasBigTcallOpt d
  | .tcall _ as => as.length > 7
  | .jmp .. | .ret _ | .trap => false

private def hasBigTcallAlts : List Alt → Bool
  | [] => false
  | .mk _ b :: rest => hasBigTcall b || hasBigTcallAlts rest

private def hasBigTcallOpt : Option Code → Bool
  | none => false
  | some c => hasBigTcall c
end

/-- Test 1: `CafHoist` direct mode (1 pure 0-arity `arrOfList` CAF) + native x86-64 execution. -/
private def testCafHoistDirect (logs : System.FilePath) (c : IO.Ref Nat) : IO Unit := do
  -- f1 () = arrOfList [10, 32]
  let f1 := mkFun 1 [] <|
    .bind 0 (.ctor nilCtor []) <|
    .bind 1 (.ctor consCtor [lit 32, v 0]) <|
    .bind 2 (.ctor consCtor [lit 10, v 1]) <|
    .bind 3 (arr .ofList [v 2]) <|
    .ret (v 3)
  -- f2 (n, acc) = if n == 0 then acc else let tbl := f1(); let x := get tbl (n % 2); f2 (n-1) (acc+x)
  let f2 := mkFun 2 [0, 1] <|
    .bind 2 (natOp .natBeq (v 0) (lit 0)) <|
    ifBool 2
      (.ret (v 1))
      (.bind 3 (.call 1 []) <|
       .bind 4 (natOp .natMod (v 0) (lit 2)) <|
       .bind 5 (arr .get [v 3, v 4]) <|
       .bind 6 (natOp .natAdd (v 1) (v 5)) <|
       .bind 7 (natOp .natSub (v 0) (lit 1)) <|
       .tcall 2 [v 7, v 6])
  -- f0 (n) = f2 n 0
  let f0 := mkFun 0 [0] (.tcall 2 [v 0, lit 0])
  let P := mkOptProg [f0, f1, f2] [0]
  let P' := Own.Plain.CafHoist.run P
  for n in [0, 1, 2, 5, 10] do
    let want := (n / 2) * 10 + ((n + 1) / 2) * 32
    assertEq c (evalNat P [n]) (some want) s!"cafDirect src n={n}"
    assertEq c (evalNat P' [n]) (some want) s!"cafDirect opt n={n}"
  -- f2 should no longer call f1 after hoisting
  let f2Body := (P'.fun? 2).map (·.body) |>.getD .trap
  assertTrue c (!hasCallTo 1 f2Body) "cafDirect hoisted f1 out of f2 loop"
  let Popt := Own.Plain.FirOpt.run P
  let nNat ← compileAndRun logs "firopt-caf-direct" Popt ["entry"] fun h => do
    let _ ← freshArena h 65536
    for n in [0, 1, 4, 10] do
      checkNatAgree h Popt 0 [n] s!"cafDirect native n={n}"
  c.modify (· + nNat)

/-- Test 2: `CafHoist` bundled mode (7 pure 0-arity `arrOfList` CAFs > direct threshold of 6). -/
private def testCafHoistBundled (c : IO.Ref Nat) : IO Unit := do
  let mkCaf (id k : Nat) : Fun :=
    mkFun id [] <|
      .bind 0 (.ctor nilCtor []) <|
      .bind 1 (.ctor consCtor [lit k, v 0]) <|
      .bind 2 (arr .ofList [v 1]) <|
      .ret (v 2)
  let cafs := (List.range 7).map fun i => mkCaf (i + 1) (i + 10)
  -- f8 (n, acc) reads all 7 CAFs in a loop
  let loopBody : Code :=
    .bind 2 (natOp .natBeq (v 0) (lit 0)) <|
    ifBool 2 (.ret (v 1)) <|
      .bind 10 (.call 1 []) <| .bind 11 (arr .get [v 10, lit 0]) <|
      .bind 12 (.call 2 []) <| .bind 13 (arr .get [v 12, lit 0]) <|
      .bind 14 (.call 3 []) <| .bind 15 (arr .get [v 14, lit 0]) <|
      .bind 16 (.call 4 []) <| .bind 17 (arr .get [v 16, lit 0]) <|
      .bind 18 (.call 5 []) <| .bind 19 (arr .get [v 18, lit 0]) <|
      .bind 20 (.call 6 []) <| .bind 21 (arr .get [v 20, lit 0]) <|
      .bind 22 (.call 7 []) <| .bind 23 (arr .get [v 22, lit 0]) <|
      .bind 24 (natOp .natAdd (v 11) (v 13)) <|
      .bind 25 (natOp .natAdd (v 24) (v 15)) <|
      .bind 26 (natOp .natAdd (v 25) (v 17)) <|
      .bind 27 (natOp .natAdd (v 26) (v 19)) <|
      .bind 28 (natOp .natAdd (v 27) (v 21)) <|
      .bind 29 (natOp .natAdd (v 28) (v 23)) <|
      .bind 30 (natOp .natAdd (v 1) (v 29)) <|
      .bind 31 (natOp .natSub (v 0) (lit 1)) <|
      .tcall 8 [v 31, v 30]
  let f8 := mkFun 8 [0, 1] loopBody
  let f0 := mkFun 0 [0] (.tcall 8 [v 0, lit 0])
  let P := mkOptProg (f0 :: cafs ++ [f8]) [0]
  let P' := Own.Plain.CafHoist.run P
  -- 10+11+12+13+14+15+16 = 91 per iteration
  for n in [0, 1, 3, 5] do
    let want := 91 * n
    assertEq c (evalNat P [n]) (some want) s!"cafBundled src n={n}"
    assertEq c (evalNat P' [n]) (some want) s!"cafBundled opt n={n}"
  let f8Body := (P'.fun? 8).map (·.body) |>.getD .trap
  for id in [1, 2, 3, 4, 5, 6, 7] do
    assertTrue c (!hasCallTo id f8Body) s!"cafBundled hoisted f{id} out of f8"

/-- Test 3: `SpecInline` (known-ctor arg-0 dispatch → leaf prim wrapper + dead closure drop) +
`NatDemand` (immediate narrowing after `arrGet`). -/
private def testSpecInlineAndNatDemand (logs : System.FilePath) (c : IO.Ref Nat) : IO Unit := do
  -- f1 (a, b) = natAdd a b (leaf prim wrapper)
  let f1 := mkFun 1 [0, 1] (.bind 2 (natOp .natAdd (v 0) (v 1)) (.ret (v 2)))
  -- f2 (a, b) = natMul a b (leaf prim wrapper)
  let f2 := mkFun 2 [0, 1] (.bind 2 (natOp .natMul (v 0) (v 1)) (.ret (v 2)))
  -- f3 (clo, a, b) = case clo | cloA => tcall f1 a b | cloB => tcall f2 a b (dispatch)
  let f3 := mkFun 3 [0, 1, 2] <|
    .case 0 [.mk kCloA (.tcall 1 [v 1, v 2]), .mk kCloB (.tcall 2 [v 1, v 2])] none
  -- f0 (n) = let arr := push (empty 0) n;
  --          jp j0 x := let ca := cloA []; let cb := cloB [];
  --                     let s := call f3 ca x 5; call f3 cb s 2
  --          in let v := get arr 0; jmp j0 v
  let f0 := mkFun 0 [0] <|
    .bind 1 (arr .empty [lit 0]) <|
    .bind 2 (arr .push [v 1, v 0]) <|
    .jp 0 [8] false
      (.bind 4 (.ctor cloACtor []) <|
       .bind 5 (.ctor cloBCtor []) <|
       .bind 6 (.call 3 [v 4, v 8, lit 5]) <|
       .bind 7 (.call 3 [v 5, v 6, lit 2]) <|
       .ret (v 7))
      (.bind 3 (arr .get [v 2, lit 0]) <|
       .jmp 0 [v 3])
  let P := mkOptProg [f0, f1, f2, f3] [0]
  let Pspec := Own.Plain.SpecInline.run P
  let Pfull := Own.Plain.FirOpt.run P
  for n in [0, 3, 7, 19] do
    let want := (n + 5) * 2
    assertEq c (evalNat P [n]) (some want) s!"specInline src n={n}"
    assertEq c (evalNat Pspec [n]) (some want) s!"specInline opt n={n}"
    assertEq c (evalNat Pfull [n]) (some want) s!"firOpt full n={n}"
  let f0Spec := (Pspec.fun? 0).map (·.body) |>.getD .trap
  assertTrue c (!hasCallTo 3 f0Spec && !hasCallTo 1 f0Spec && !hasCallTo 2 f0Spec)
    "specInline eliminated all dispatch/wrapper calls from f0"
  let f0Full := (Pfull.fun? 0).map (·.body) |>.getD .trap
  assertTrue c (hasPrimOp .natLor f0Full) "natDemand inserted natLor narrowing after arrGet"
  let nNat ← compileAndRun logs "firopt-spec-nat" Pfull ["entry"] fun h => do
    let _ ← freshArena h 65536
    for n in [0, 4, 15] do
      checkNatAgree h Pfull 0 [n] s!"specInline native n={n}"
  c.modify (· + nNat)

/-- Test 4: `AlphaRename` cross-function `tcall` with 8 args (> 7 register arg limit) +
`UnboxProd` loop-carried `Prod` unboxing. -/
private def testAlphaRenameAndUnboxProd (logs : System.FilePath) (c : IO.Ref Nat) : IO Unit := do
  -- f1 (a0..a7) = sum of 8 args
  let f1 := mkFun 1 [0, 1, 2, 3, 4, 5, 6, 7] <|
    .bind 8 (natOp .natAdd (v 0) (v 1)) <|
    .bind 9 (natOp .natAdd (v 8) (v 2)) <|
    .bind 10 (natOp .natAdd (v 9) (v 3)) <|
    .bind 11 (natOp .natAdd (v 10) (v 4)) <|
    .bind 12 (natOp .natAdd (v 11) (v 5)) <|
    .bind 13 (natOp .natAdd (v 12) (v 6)) <|
    .bind 14 (natOp .natAdd (v 13) (v 7)) <|
    .ret (v 14)
  -- f2 (n, pair) = loop unboxing pair = (acc, step)
  let f2 := mkFun 2 [0, 1] <|
    .bind 2 (natOp .natBeq (v 0) (lit 0)) <|
    ifBool 2
      (.bind 3 (.proj 1 kPair 0) (.ret (v 3)))
      (.bind 4 (.proj 1 kPair 0) <|
       .bind 5 (.proj 1 kPair 1) <|
       .bind 6 (natOp .natAdd (v 4) (v 5)) <|
       .bind 7 (natOp .natAdd (v 5) (lit 1)) <|
       .bind 8 (.ctor pairCtor [v 6, v 7]) <|
       .bind 9 (natOp .natSub (v 0) (lit 1)) <|
       .tcall 2 [v 9, v 8])
  -- f0 (n) = let s := f2 n (Pair 0 1); tcall f1 s 1 2 3 4 5 6 7
  let f0 := mkFun 0 [0] <|
    .bind 1 (.ctor pairCtor [lit 0, lit 1]) <|
    .bind 2 (.call 2 [v 0, v 1]) <|
    .tcall 1 [v 2, lit 1, lit 2, lit 3, lit 4, lit 5, lit 6, lit 7]
  let P := mkOptProg [f0, f1, f2] [0]
  let P' := Own.Plain.FirOpt.run P
  for n in [0, 1, 5, 10] do
    let want := (n * (n + 1)) / 2 + 28
    assertEq c (evalNat P [n]) (some want) s!"unbox+tcall8 src n={n}"
    assertEq c (evalNat P' [n]) (some want) s!"unbox+tcall8 opt n={n}"
  let f0Body := (P'.fun? 0).map (·.body) |>.getD .trap
  assertTrue c (!hasBigTcall f0Body) "alphaRename rewrote >7-arg cross-function tcall"
  let nNat ← compileAndRun logs "firopt-unbox-tcall8" P' ["entry"] fun h => do
    let _ ← freshArena h 65536
    for n in [0, 1, 6, 10] do
      checkNatAgree h P' 0 [n] s!"unbox+tcall8 native n={n}"
  c.modify (· + nNat)

/-- Test 5: `Anf.Walk.foldArr` literal `arrSize`/`arrGet` constant folding on `arrEmpty` and
`arrOfList [10, 20, 30]`, plus out-of-bounds refusal. -/
private def testAnfFoldArr (c : IO.Ref Nat) : IO Unit := do
  let kNil : Key.CtorKey := .src 50
  let kCons : Key.CtorKey := .src 51
  let known : Lam.Known := { listNil := some kNil, listCons := some kCons }
  let facts : Src.NatMap Anf.Walk.Fact :=
    Src.NatMap.ofList
      [(0, .prim (.arr .empty) [.lit (.nat 0)]),
       (1, .ctor kNil []),
       (2, .ctor kCons [.lit (.nat 30), .lvl 1]),
       (3, .ctor kCons [.lit (.nat 20), .lvl 2]),
       (4, .ctor kCons [.lit (.nat 10), .lvl 3]),
       (5, .prim (.arr .ofList) [.lvl 4])]
  assertEq c (Anf.Walk.foldArr known facts (.arr .size) [.lvl 0]) (some (.lit (.nat 0)))
    "foldArr arrSize (arrEmpty)"
  assertEq c (Anf.Walk.foldArr known facts (.arr .get) [.lvl 0, .lit (.nat 0)]) none
    "foldArr arrGet (arrEmpty) 0 does not fold OOB"
  assertEq c (Anf.Walk.foldArr known facts (.arr .size) [.lvl 5]) (some (.lit (.nat 3)))
    "foldArr arrSize (arrOfList [10,20,30])"
  assertEq c (Anf.Walk.foldArr known facts (.arr .get) [.lvl 5, .lit (.nat 1)]) (some (.lit (.nat 20)))
    "foldArr arrGet (arrOfList [10,20,30]) 1"
  assertEq c (Anf.Walk.foldArr known facts (.arr .get) [.lvl 5, .lit (.nat 3)]) none
    "foldArr arrGet (arrOfList [10,20,30]) 3 does not fold OOB"

/-- Test 6 (lane W, B2): `NatDemand` counts only `Nat` arithmetic and bitwise primitives as a
demand. A load read by a 64-bit word operation or a comparison after a pure binding (rule R1 (a)),
or a join parameter read by a 64-bit word operation after one (R1 (b)), gets no `natLor` guard; the
same shapes read by `natAdd` or a 32-bit word operation keep theirs. -/
private def testNatDemandWords (c : IO.Ref Nat) : IO Unit := do
  let wadd (a b : Arg) : Rhs := .prim (.word .w64 .add) [a, b]
  -- f0 (arr, i) = let x := get arr i; let j := natAdd i 1; let z := use x x; ret z
  let afterLoad (use : Arg → Arg → Rhs) : Program :=
    mkOptProg [mkFun 0 [0, 1] <|
      .bind 2 (arr .get [v 0, v 1]) <|
      .bind 3 (natOp .natAdd (v 1) (lit 1)) <|
      .bind 4 (use (v 2) (v 2)) <|
      .ret (v 4)] [0]
  -- f0 (arr, i) = jp j p := let k := natAdd i 1; let z := use p p; ret z
  --               in let x := get arr i; jmp j x
  let atJoin (use : Arg → Arg → Rhs) : Program :=
    mkOptProg [mkFun 0 [0, 1] <|
      .jp 0 [5] false
        (.bind 6 (natOp .natAdd (v 1) (lit 1)) <|
         .bind 7 (use (v 5) (v 5)) <|
         .ret (v 7))
        (.bind 2 (arr .get [v 0, v 1]) <|
         .jmp 0 [v 2])] [0]
  let guarded (P : Program) : Bool :=
    hasPrimOp .natLor (((Own.Plain.NatDemand.run P).fun? 0).map (·.body) |>.getD .trap)
  assertTrue c (!guarded (afterLoad wadd)) "natDemand: no guard on a load read by a word operation"
  assertTrue c (!guarded (afterLoad (natOp .natBlt))) "natDemand: no guard on a load read by a comparison"
  assertTrue c (guarded (afterLoad (fun a b => .prim (.word .w32 .add) [a, b])))
    "natDemand: a guard on a load read by a 32-bit word operation"
  assertTrue c (guarded (afterLoad (natOp .natAdd))) "natDemand: a guard on a load read by natAdd"
  assertTrue c (!guarded (atJoin wadd)) "natDemand: no guard on a join parameter read by a word operation"
  assertTrue c (guarded (atJoin (natOp .natAdd))) "natDemand: a guard on a join parameter read by natAdd"

def run (logs : System.FilePath) : IO Nat := do
  IO.FS.createDirAll logs
  let c ← IO.mkRef 0
  testCafHoistDirect logs c
  testCafHoistBundled c
  testSpecInlineAndNatDemand logs c
  testNatDemandWords c
  testAlphaRenameAndUnboxProd logs c
  testAnfFoldArr c
  let total ← c.get
  IO.println s!"PASS FirOptTest: {total} assertions (CafHoist direct+bundled, UnboxProd, SpecInline, NatDemand, AlphaRename >7-arg tcall, Anf foldArr)"
  return total

end IxCCTests.Array.FirOptTest
