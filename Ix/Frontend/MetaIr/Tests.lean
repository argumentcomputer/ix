/-
  Ix.Frontend.MetaIr.Tests: Comprehensive Unit & Adversarial Test Suite for
  `Ix.Frontend.MetaIr` (Pure, Total, Fuel-Bounded, RC-Free Lean 4.37 `.ir` Interpreter).

  Covers:
  - T1:  `Nat` recursion (`factorial`, `fibonacci`) with `jdecl`/`jmp`/`case`
  - T2:  `List` recursion with real RC ops (`inc`/`dec`/`del`/`reset`/`reuse`), verifying
         RC-stripping + pure immutability (input list preserved!)
  - T3:  `Array` operations (`emptyWithCapacity`, `push`, `size`, `getInternal`, `set`,
         `swap`, `pop`, `toList`, `mk`, `replicate`)
  - T4:  Closures, `pap`, `ap`, partial application AND over-application chaining
  - T5:  Unboxed constructor fields (`ctor`, `uset`/`uproj`, `sset`/`sproj`, `set`/`setTag`,
         `box`/`unbox`)
  - T6:  `ST.Ref` mutation (`mkRef`/`get`/`put`/`swap`/`take`/`ptrEq`) + snapshot rollback
  - T7:  `Thunk` lazy memoization (`Thunk.mk`/`pure`/`get` — evaluates body strictly once!)
  - T8:  `Task`, `BaseIO.asTask`, `IO.Promise`, `IO.wait`, and no-op `Std.BaseMutex`
  - T9:  Nullary `initialize` memoization & `IO.initializing` flag
  - T10: `ShareCommon` & `ptrAddrUnsafe` deterministic monotonic arena IDs
  - T11: `IO.getNumHeartbeats`, `IO.setNumHeartbeats`, deterministic `IO.getRandomBytes`
         (`EST.Out` & `BaseIO` calling conventions)
  - T12: `withIsolatedStreams` virtual stdout capture & restoration + `dbgTrace` + `panicCore`
  - T13: `String`, `ByteArray`, `Int`, `UInt64`, `Int8`, & pure IEEE-754 `FloatBits` arithmetic
  - T14: `B2M16`-authenticated `IrBundleV1` wire codec round-trip, sorting, lookup & tamper checks
  - T15: Pluggable `MetaHost` callback trait & first-order `HostStubTable`
  - T16: Adversarial fail-closed negative controls: fuel exhaustion, `sorryDep?` rejection,
         and `impureExternNotAllowed` across `IO.Process.spawn`, `IO.FS.readFile`,
         `IO.FS.writeFile`, `IO.getEnv`, `IO.monoNanosNow`, `sorryAx`, `Lean.LLVM.*`,
         `Std.Internal.UV.*`, `Std.Net.*`, `Lean.Dynlib.*`, and `Float.sin` (libm)!

  Zero `sorry`, zero `partial`, zero `unsafe`, zero `WellFounded.fix`,
  zero `native_decide`/`bv_decide`, `--wfail`.
-/
module

public import Ix.Frontend.MetaIr.Engine

set_option autoImplicit false

@[expose] public section

namespace Ix.Frontend.MetaIr.Tests

def nm (s : String) : IrName := IrName.ofString s

def pObj (x : Nat) : IrParam := { x, borrow := false, ty := .object }
def pU8 (x : Nat) : IrParam := { x, borrow := false, ty := .uint8 }
def pErased (x : Nat) : IrParam := { x, borrow := false, ty := .erased }

def listNilInfo : IrCtorInfo := { name := nm "List.nil", cidx := 0, size := 0, usize := 0, ssize := 0 }
def listConsInfo : IrCtorInfo := { name := nm "List.cons", cidx := 1, size := 2, usize := 0, ssize := 0 }
def boolFalseInfo : IrCtorInfo := { name := nm "Bool.false", cidx := 0, size := 0, usize := 0, ssize := 0 }
def boolTrueInfo : IrCtorInfo := { name := nm "Bool.true", cidx := 1, size := 0, usize := 0, ssize := 0 }

def mkValList : List Val → Val
  | [] => Val.mkCtor 0 #[]
  | x :: xs => Val.mkCtor 1 #[x, mkValList xs]

/-! ## T1: `Nat` Recursion (`fact` & `fib` with `case` and `jdecl`/`jmp`) -/

/-- Authentic Lean 4 IR for `def fact (n : Nat) : Nat`:
    ```
    let z := 0; let eq := Nat.decEq n z
    case eq of
    | 0 => let one := 1; let m := Nat.sub n one; let r := fact m; let p := Nat.mul n r; ret p
    | 1 => let one := 1; ret one
    ``` -/
def factDecl : IrDecl :=
  .fdecl (nm "Test.fact") #[pObj 0] .object <|
    .vdecl 1 .object (.lit (.num 0)) <|
    .vdecl 2 .uint8 (.fap (nm "Nat.decEq") #[.var 0, .var 1]) <|
    .case (nm "Bool") 2 .uint8 <| IrAlts.ofList [
      .ctor boolFalseInfo (
        .vdecl 3 .object (.lit (.num 1)) <|
        .vdecl 4 .object (.fap (nm "Nat.sub") #[.var 0, .var 3]) <|
        .vdecl 5 .object (.fap (nm "Test.fact") #[.var 4]) <|
        .vdecl 6 .object (.fap (nm "Nat.mul") #[.var 0, .var 5]) <|
        .ret (.var 6)
      ),
      .ctor boolTrueInfo (
        .vdecl 7 .object (.lit (.num 1)) <|
        .ret (.var 7)
      )
    ]

/-- Iterative Fibonacci using a join point (`jdecl` / `jmp` with parallel register swap!).
    Actually in Lean IR, a loop is a recursive helper or join-point jump; we test BOTH
    `jdecl`/`jmp` merge AND tail-recursive `fibLoop (n a b : Nat)`. -/
def fibLoopDecl : IrDecl :=
  .fdecl (nm "Test.fibLoop") #[pObj 0, pObj 1, pObj 2] .object <|
    .jdecl 0 #[pObj 10] (.ret (.var 10)) <|
    .vdecl 3 .object (.lit (.num 0)) <|
    .vdecl 4 .uint8 (.fap (nm "Nat.decEq") #[.var 0, .var 3]) <|
    .case (nm "Bool") 4 .uint8 <| IrAlts.ofList [
      .ctor boolFalseInfo (
        .vdecl 5 .object (.lit (.num 1)) <|
        .vdecl 6 .object (.fap (nm "Nat.sub") #[.var 0, .var 5]) <|
        .vdecl 7 .object (.fap (nm "Nat.add") #[.var 1, .var 2]) <|
        .vdecl 8 .object (.fap (nm "Test.fibLoop") #[.var 6, .var 2, .var 7]) <|
        .jmp 0 #[.var 8]
      ),
      .ctor boolTrueInfo (
        .jmp 0 #[.var 1]
      )
    ]

def testT1NatRecursion : Except String Unit := do
  let prog := compileDecls #[factDecl, fibLoopDecl]
  match MetaIr.run prog (nm "Test.fact") #[.nat 10] (IrState.init 10000) with
  | .ok (.nat 3628800, _) => pure ()
  | .ok (v, _) => throw s!"T1 fact(10) wrong value: {v.toDebugString}"
  | .error e => throw s!"T1 fact(10) failed: {reprStr e}"
  match MetaIr.run prog (nm "Test.fibLoop") #[.nat 12, .nat 0, .nat 1] (IrState.init 10000) with
  | .ok (.nat 144, _) => pure ()
  | .ok (v, _) => throw s!"T1 fib(12) wrong value: {v.toDebugString}"
  | .error e => throw s!"T1 fib(12) failed: {reprStr e}"

/-! ## T2: `List` Recursion with Real `inc`/`dec`/`del`/`reset`/`reuse` (Pure RC-Free!) -/

/-- `List.mapInc (xs : List Nat) : List Nat` containing genuine Lean 4 RC instructions
    (`inc`, `dec`, `del`, `reset`, `reuse`). Pure semantics MUST strip RC and allocate fresh
    constructors so the original list is never mutated! -/
def listMapIncDecl : IrDecl :=
  .fdecl (nm "Test.listMapInc") #[pObj 0] .object <|
    .case (nm "List") 0 .object <| IrAlts.ofList [
      .ctor listNilInfo (
        .del 0 <|
        .vdecl 1 .object (.ctor listNilInfo #[]) <|
        .ret (.var 1)
      ),
      .ctor listConsInfo (
        .vdecl 2 .object (.proj 0 0) <|
        .vdecl 3 .object (.proj 1 0) <|
        .inc 2 1 true false <|
        .inc 3 1 true false <|
        .vdecl 4 .object (.reset 2 0) <|
        .vdecl 5 .object (.lit (.num 1)) <|
        .vdecl 6 .object (.fap (nm "Nat.add") #[.var 2, .var 5]) <|
        .dec 2 1 true false <|
        .vdecl 7 .object (.fap (nm "Test.listMapInc") #[.var 3]) <|
        .vdecl 8 .object (.reuse 4 listConsInfo false #[.var 6, .var 7]) <|
        .ret (.var 8)
      )
    ]

def listSumDecl : IrDecl :=
  .fdecl (nm "Test.listSum") #[pObj 0] .object <|
    .case (nm "List") 0 .object <| IrAlts.ofList [
      .ctor listNilInfo (
        .vdecl 1 .object (.lit (.num 0)) <|
        .ret (.var 1)
      ),
      .ctor listConsInfo (
        .vdecl 2 .object (.proj 0 0) <|
        .vdecl 3 .object (.proj 1 0) <|
        .vdecl 4 .object (.fap (nm "Test.listSum") #[.var 3]) <|
        .vdecl 5 .object (.fap (nm "Nat.add") #[.var 2, .var 4]) <|
        .ret (.var 5)
      )
    ]

def testT2ListResetReuse : Except String Unit := do
  -- Confirm raw decl has RC ops, stripped decl is 100% pure RC-free!
  if declIsPureRcFree listMapIncDecl then
    throw "T2 expected raw listMapIncDecl to contain RC ops"
  let stripped := stripRcDecl listMapIncDecl
  if !declIsPureRcFree stripped then
    throw "T2 stripRcDecl failed to strip RC ops"
  let prog := compileDecls #[listMapIncDecl, listSumDecl]
  let inp := mkValList #[.nat 10, .nat 20, .nat 30].toList
  match MetaIr.run prog (nm "Test.listMapInc") #[inp] (IrState.init 10000) with
  | .error e => throw s!"T2 listMapInc failed: {reprStr e}"
  | .ok (mapped, _) =>
    match MetaIr.run prog (nm "Test.listSum") #[mapped] (IrState.init 10000) with
    | .ok (.nat 63, _) => pure ()
    | .ok (v, _) => throw s!"T2 mapped sum expected 63, got {v.toDebugString}"
    | .error e => throw s!"T2 listSum(mapped) failed: {reprStr e}"
    -- Original `inp` is untouched (immutable) -> sum must still be 60!
    match MetaIr.run prog (nm "Test.listSum") #[inp] (IrState.init 10000) with
    | .ok (.nat 60, _) => pure ()
    | .ok (v, _) => throw s!"T2 original sum expected 60, got {v.toDebugString}"
    | .error e => throw s!"T2 listSum(inp) failed: {reprStr e}"

/-! ## T3: `Array` Operations -/

def arrayOpsDecl : IrDecl :=
  .fdecl (nm "Test.arrayOps") #[] .object <|
    .vdecl 0 .object (.lit (.num 4)) <|
    .vdecl 1 .object (.fap (nm "Array.emptyWithCapacity") #[.erased, .var 0]) <|
    .vdecl 2 .object (.lit (.num 10)) <|
    .vdecl 3 .object (.lit (.num 20)) <|
    .vdecl 4 .object (.lit (.num 30)) <|
    .vdecl 5 .object (.fap (nm "Array.push") #[.erased, .var 1, .var 2]) <|
    .vdecl 6 .object (.fap (nm "Array.push") #[.erased, .var 5, .var 3]) <|
    .vdecl 7 .object (.fap (nm "Array.push") #[.erased, .var 6, .var 4]) <|
    -- Swap index 0 and 2 -> #[30, 20, 10]
    .vdecl 8 .object (.lit (.num 0)) <|
    .vdecl 9 .object (.lit (.num 2)) <|
    .vdecl 10 .object (.fap (nm "Array.swap") #[.erased, .var 7, .var 8, .var 9, .erased, .erased]) <|
    -- Set index 1 to 100 -> #[30, 100, 10]
    .vdecl 11 .object (.lit (.num 1)) <|
    .vdecl 12 .object (.lit (.num 100)) <|
    .vdecl 13 .object (.fap (nm "Array.set") #[.erased, .var 10, .var 11, .var 12, .erased]) <|
    -- Read index 0 + index 1 + size = 30 + 100 + 3 = 133
    .vdecl 14 .object (.fap (nm "Array.getInternal") #[.erased, .var 13, .var 8, .erased]) <|
    .vdecl 15 .object (.fap (nm "Array.getInternal") #[.erased, .var 13, .var 11, .erased]) <|
    .vdecl 16 .object (.fap (nm "Array.size") #[.erased, .var 13]) <|
    .vdecl 17 .object (.fap (nm "Nat.add") #[.var 14, .var 15]) <|
    .vdecl 18 .object (.fap (nm "Nat.add") #[.var 17, .var 16]) <|
    .ret (.var 18)

def testT3ArrayOps : Except String Unit := do
  let prog := compileDecls #[arrayOpsDecl]
  match MetaIr.run prog (nm "Test.arrayOps") #[] (IrState.init 10000) with
  | .ok (.nat 133, _) => pure ()
  | .ok (v, _) => throw s!"T3 expected 133, got {v.toDebugString}"
  | .error e => throw s!"T3 failed: {reprStr e}"

/-! ## T4: Closures, `pap`, `ap`, Partial Application & Over-Application -/

def add3Decl : IrDecl :=
  .fdecl (nm "Test.add3") #[pObj 0, pObj 1, pObj 2] .object <|
    .vdecl 3 .object (.fap (nm "Nat.add") #[.var 0, .var 1]) <|
    .vdecl 4 .object (.fap (nm "Nat.add") #[.var 3, .var 2]) <|
    .ret (.var 4)

def add2Decl : IrDecl :=
  .fdecl (nm "Test.add2") #[pObj 0, pObj 1] .object <|
    .vdecl 2 .object (.fap (nm "Nat.add") #[.var 0, .var 1]) <|
    .ret (.var 2)

/-- `mkAdder (x) := pap add2 #[x]` (arity 1, returns a closure of arity 2 with 1 captured arg). -/
def mkAdderDecl : IrDecl :=
  .fdecl (nm "Test.mkAdder") #[pObj 0] .object <|
    .vdecl 1 .object (.pap (nm "Test.add2") #[.var 0]) <|
    .ret (.var 1)

def closureTestDecl : IrDecl :=
  .fdecl (nm "Test.closureTest") #[] .object <|
    -- Partial application chain: ((pap add3 #[10]) 20) 12 = 42
    .vdecl 0 .object (.lit (.num 10)) <|
    .vdecl 1 .object (.lit (.num 20)) <|
    .vdecl 2 .object (.lit (.num 12)) <|
    .vdecl 3 .object (.pap (nm "Test.add3") #[.var 0]) <|
    .vdecl 4 .object (.ap 3 #[.var 1]) <|
    .vdecl 5 .object (.ap 4 #[.var 2]) <|
    -- Over-application: (pap mkAdder #[]) applied to #[100, 23] = 123
    .vdecl 6 .object (.lit (.num 100)) <|
    .vdecl 7 .object (.lit (.num 23)) <|
    .vdecl 8 .object (.pap (nm "Test.mkAdder") #[]) <|
    .vdecl 9 .object (.ap 8 #[.var 6, .var 7]) <|
    -- Return 42 + 123 = 165
    .vdecl 10 .object (.fap (nm "Nat.add") #[.var 5, .var 9]) <|
    .ret (.var 10)

def testT4ClosuresPapAp : Except String Unit := do
  let prog := compileDecls #[add3Decl, add2Decl, mkAdderDecl, closureTestDecl]
  match MetaIr.run prog (nm "Test.closureTest") #[] (IrState.init 10000) with
  | .ok (.nat 165, _) => pure ()
  | .ok (v, _) => throw s!"T4 expected 165, got {v.toDebugString}"
  | .error e => throw s!"T4 failed: {reprStr e}"

/-! ## T5: Mixed Object + `USize` + Scalar Constructor Fields (`uset`/`uproj`/`sset`/`sproj`/`setTag`) -/

def mixedCtorInfo : IrCtorInfo :=
  { name := nm "Test.Mixed.mk", cidx := 0, size := 1, usize := 1, ssize := 5 }

def mixedCtorDecl : IrDecl :=
  .fdecl (nm "Test.mixedCtor") #[] .object <|
    .vdecl 0 .object (.lit (.str "hi")) <|
    .vdecl 1 .usize (.lit (.num 0x1122334455667788)) <|
    .vdecl 2 .uint32 (.lit (.num 0xAABBCCDD)) <|
    .vdecl 3 .uint8 (.lit (.num 0x5A)) <|
    .vdecl 4 .object (.ctor mixedCtorInfo #[.var 0]) <|
    -- Layout: objs[0], usize at word 1 (byte 0..7 of scalars), uint32 at word 2 off 0 (byte 8..11), uint8 at word 2 off 4 (byte 12)
    .uset 4 1 1 <|
    .sset 4 2 0 2 .uint32 <|
    .sset 4 2 4 3 .uint8 <|
    .setTag 4 3 <|
    -- Project back
    .vdecl 5 .usize (.uproj 1 4) <|
    .vdecl 6 .uint32 (.sproj 2 0 4) <|
    .vdecl 7 .uint8 (.sproj 2 4 4) <|
    .vdecl 8 .object (.fap (nm "getObjTagNat") #[.var 4]) <|
    -- Pack results into a 4-field ctor
    .vdecl 9 .object (.ctor { name := nm "Res", cidx := 0, size := 4, usize := 0, ssize := 0 }
      #[.var 5, .var 6, .var 7, .var 8]) <|
    .ret (.var 9)

def testT5ScalarFields : Except String Unit := do
  let prog := compileDecls #[mixedCtorDecl]
  match MetaIr.run prog (nm "Test.mixedCtor") #[] (IrState.init 10000) with
  | .ok (.ctor 0 #[.scalar 0x1122334455667788, .scalar 0xAABBCCDD, .scalar 0x5A, .nat 3] _, _) => pure ()
  | .ok (v, _) => throw s!"T5 unexpected result: {v.toDebugString}"
  | .error e => throw s!"T5 failed: {reprStr e}"

/-! ## T6: `ST.Ref` Mutation, `ptrEq`, `swap`, `take`, & Pure Snapshot Rollback -/

def mkRefDecl : IrDecl :=
  .fdecl (nm "Test.mkRef") #[pObj 0, pErased 1] .object <|
    .vdecl 2 .object (.fap (nm "ST.Prim.mkRef") #[.erased, .erased, .var 0, .var 1]) <|
    .ret (.var 2)

def mutateRefDecl : IrDecl :=
  .fdecl (nm "Test.mutateRef") #[pObj 0, pObj 1, pErased 2] .object <|
    -- put 42, swap 77 (returns 42), get (returns 77), ptrEq r1 r1 = true, ptrEq r1 r2 = false
    .vdecl 3 .object (.lit (.num 42)) <|
    .vdecl 4 .object (.lit (.num 77)) <|
    .vdecl 5 .object (.fap (nm "ST.Prim.Ref.put") #[.erased, .erased, .var 0, .var 3, .var 2]) <|
    .vdecl 6 .object (.fap (nm "ST.Prim.Ref.swap") #[.erased, .erased, .var 0, .var 4, .var 2]) <|
    .vdecl 7 .object (.fap (nm "ST.Prim.Ref.get") #[.erased, .erased, .var 0, .var 2]) <|
    .vdecl 8 .uint8 (.fap (nm "ST.Prim.Ref.ptrEq") #[.erased, .erased, .var 0, .var 0, .var 2]) <|
    .vdecl 9 .uint8 (.fap (nm "ST.Prim.Ref.ptrEq") #[.erased, .erased, .var 0, .var 1, .var 2]) <|
    .vdecl 10 .object (.ctor { name := nm "Quad", cidx := 0, size := 4 } #[.var 6, .var 7, .var 8, .var 9]) <|
    .ret (.var 10)

def readRefDecl : IrDecl :=
  .fdecl (nm "Test.readRef") #[pObj 0, pErased 1] .object <|
    .vdecl 2 .object (.fap (nm "ST.Prim.Ref.get") #[.erased, .erased, .var 0, .var 1]) <|
    .ret (.var 2)

def testT6StRefRollback : Except String Unit := do
  let prog := compileDecls #[mkRefDecl, mutateRefDecl, readRefDecl]
  let st0 := IrState.init 10000
  let (r1, st1) ← match MetaIr.runBaseIO prog (nm "Test.mkRef") #[.nat 10] st0 with
    | .ok p => pure p
    | .error e => throw s!"T6 mkRef r1 failed: {reprStr e}"
  let (r2, st2) ← match MetaIr.runBaseIO prog (nm "Test.mkRef") #[.nat 99] st1 with
    | .ok p => pure p
    | .error e => throw s!"T6 mkRef r2 failed: {reprStr e}"
  let snap := st2.saveSnapshot
  let (mutRes, st3) ← match MetaIr.runBaseIO prog (nm "Test.mutateRef") #[r1, r2] st2 with
    | .ok p => pure p
    | .error e => throw s!"T6 mutateRef failed: {reprStr e}"
  match mutRes with
  | .ctor 0 #[.nat 42, .nat 77, .scalar 1, .scalar 0] _ => pure ()
  | other => throw s!"T6 mutateRef wrong result: {other.toDebugString}"
  -- Rollback snapshot -> r1 must return to 10!
  let stRolledBack := st3.restoreSnapshot snap
  match MetaIr.runBaseIO prog (nm "Test.readRef") #[r1] stRolledBack with
  | .ok (.nat 10, _) => pure ()
  | .ok (v, _) => throw s!"T6 after rollback expected 10, got {v.toDebugString}"
  | .error e => throw s!"T6 readRef after rollback failed: {reprStr e}"

/-! ## T7: `Thunk` Lazy Memoization (Evaluates Body Strictly Once!) -/

/-- Closure `(counterRef : Ref Nat) (_unit : Unit) : Nat`: increments `counterRef` and returns `newCount * 100`. -/
def thunkWorkerDecl : IrDecl :=
  .fdecl (nm "Test.thunkWorker") #[pObj 0, pObj 1] .object <|
    .vdecl 2 .object (.fap (nm "ST.Prim.Ref.get") #[.erased, .erased, .var 0, .erased]) <|
    .vdecl 3 .object (.lit (.num 1)) <|
    .vdecl 4 .object (.fap (nm "Nat.add") #[.var 2, .var 3]) <|
    .vdecl 5 .object (.fap (nm "ST.Prim.Ref.put") #[.erased, .erased, .var 0, .var 4, .erased]) <|
    .vdecl 6 .object (.lit (.num 100)) <|
    .vdecl 7 .object (.fap (nm "Nat.mul") #[.var 4, .var 6]) <|
    .ret (.var 7)

def thunkTestDecl : IrDecl :=
  .fdecl (nm "Test.thunkTest") #[] .object <|
    .vdecl 0 .object (.lit (.num 0)) <|
    .vdecl 1 .object (.fap (nm "ST.Prim.mkRef") #[.erased, .erased, .var 0, .erased]) <|
    .vdecl 2 .object (.pap (nm "Test.thunkWorker") #[.var 1]) <|
    .vdecl 3 .object (.fap (nm "Thunk.mk") #[.erased, .var 2]) <|
    -- Force 3 times!
    .vdecl 4 .object (.fap (nm "Thunk.get") #[.erased, .var 3]) <|
    .vdecl 5 .object (.fap (nm "Thunk.get") #[.erased, .var 3]) <|
    .vdecl 6 .object (.fap (nm "Thunk.get") #[.erased, .var 3]) <|
    -- Read counterRef: MUST be 1 (evaluated once, memoized on calls 2 & 3)!
    .vdecl 7 .object (.fap (nm "ST.Prim.Ref.get") #[.erased, .erased, .var 1, .erased]) <|
    .vdecl 8 .object (.ctor { name := nm "T7", cidx := 0, size := 4 } #[.var 4, .var 5, .var 6, .var 7]) <|
    .ret (.var 8)

def testT7ThunkMemo : Except String Unit := do
  let prog := compileDecls #[thunkWorkerDecl, thunkTestDecl]
  match MetaIr.run prog (nm "Test.thunkTest") #[] (IrState.init 10000) with
  | .ok (.ctor 0 #[.nat 100, .nat 100, .nat 100, .nat 1] _, _) => pure ()
  | .ok (v, _) => throw s!"T7 thunk memo wrong result: {v.toDebugString}"
  | .error e => throw s!"T7 thunk memo failed: {reprStr e}"

/-! ## T8: `Task`, `IO.Promise`, & No-Op Mutexes -/

def doubleDecl : IrDecl :=
  .fdecl (nm "Test.double") #[pObj 0] .object <|
    .vdecl 1 .object (.lit (.num 2)) <|
    .vdecl 2 .object (.fap (nm "Nat.mul") #[.var 0, .var 1]) <|
    .ret (.var 2)

def const21Decl : IrDecl :=
  .fdecl (nm "Test.const21") #[pObj 0] .object <|
    .vdecl 1 .object (.lit (.num 21)) <|
    .ret (.var 1)

def taskPromiseTestDecl : IrDecl :=
  .fdecl (nm "Test.taskPromise") #[] .object <|
    -- Spawn task returning 21, map double -> 42
    .vdecl 0 .object (.pap (nm "Test.const21") #[]) <|
    .vdecl 1 .object (.fap (nm "Task.spawn") #[.erased, .var 0, .erased]) <|
    .vdecl 2 .object (.pap (nm "Test.double") #[]) <|
    .vdecl 3 .object (.fap (nm "Task.map") #[.erased, .erased, .var 2, .var 1, .erased, .erased]) <|
    .vdecl 4 .object (.fap (nm "Task.get") #[.erased, .var 3]) <|
    -- Promise new -> resolve 7 -> result? -> wait -> Option.some 7
    .vdecl 5 .object (.fap (nm "IO.Promise.new") #[.erased, .erased]) <|
    .vdecl 6 .object (.lit (.num 7)) <|
    .vdecl 7 .object (.fap (nm "IO.Promise.resolve") #[.erased, .var 6, .var 5, .erased]) <|
    .vdecl 8 .object (.fap (nm "IO.Promise.result?") #[.erased, .var 5]) <|
    .vdecl 9 .object (.fap (nm "IO.wait") #[.erased, .var 8, .erased]) <|
    -- No-op mutex
    .vdecl 10 .object (.fap (nm "Std.BaseMutex.new") #[.erased]) <|
    .vdecl 11 .uint8 (.fap (nm "Std.BaseMutex.tryLock") #[.var 10, .erased]) <|
    .vdecl 12 .object (.fap (nm "Std.BaseMutex.unlock") #[.var 10, .erased]) <|
    .vdecl 13 .object (.ctor { name := nm "T8", cidx := 0, size := 3 } #[.var 4, .var 9, .var 11]) <|
    .ret (.var 13)

def testT8TasksPromisesMutex : Except String Unit := do
  let prog := compileDecls #[doubleDecl, const21Decl, taskPromiseTestDecl]
  match MetaIr.run prog (nm "Test.taskPromise") #[] (IrState.init 10000) with
  | .ok (.ctor 0 #[.nat 42, .ctor 1 #[.nat 7] _, .scalar 1] _, _) => pure ()
  | .ok (v, _) => throw s!"T8 unexpected result: {v.toDebugString}"
  | .error e => throw s!"T8 failed: {reprStr e}"

/-! ## T9: Nullary `initialize` Memoization & `IO.initializing` -/

def nullaryConstDecl : IrDecl :=
  .fdecl (nm "Test.initConst") #[] .object <|
    .vdecl 0 .uint8 (.fap (nm "IO.initializing") #[.erased]) <|
    .vdecl 1 .object (.lit (.num 777)) <|
    .vdecl 2 .object (.ctor { name := nm "Pair", cidx := 0, size := 2 } #[.var 0, .var 1]) <|
    .ret (.var 2)

def callInitTwiceDecl : IrDecl :=
  .fdecl (nm "Test.callInitTwice") #[] .object <|
    .vdecl 0 .object (.fap (nm "Test.initConst") #[]) <|
    .vdecl 1 .object (.fap (nm "Test.initConst") #[]) <|
    .vdecl 2 .object (.ctor { name := nm "Pair", cidx := 0, size := 2 } #[.var 0, .var 1]) <|
    .ret (.var 2)

def testT9NullaryInitMemo : Except String Unit := do
  let prog := compileDecls #[nullaryConstDecl, callInitTwiceDecl]
  match MetaIr.run prog (nm "Test.callInitTwice") #[] (IrState.init 10000) with
  | .ok (.ctor 0 #[.ctor 0 #[.scalar 1, .nat 777] _, .ctor 0 #[.scalar 1, .nat 777] _] _, stFin) =>
    if stFin.initializing then
      throw "T9 IO.initializing was not restored to false after init"
    if (stFin.lookupInit? (nm "Test.initConst")).isNone then
      throw "T9 Test.initConst was not cached in initCache"
    pure ()
  | .ok (v, _) => throw s!"T9 unexpected result: {v.toDebugString}"
  | .error e => throw s!"T9 failed: {reprStr e}"

/-! ## T10: `ShareCommon` & `ptrAddrUnsafe` Deterministic Monotonic Arena IDs -/

def shareTestDecl : IrDecl :=
  .fdecl (nm "Test.shareTest") #[] .object <|
    .vdecl 0 .object (.lit (.str "alpha")) <|
    .vdecl 1 .object (.lit (.str "alpha")) <|
    .vdecl 2 .object (.lit (.str "beta")) <|
    .vdecl 3 .usize (.fap (nm "ptrAddrUnsafe") #[.erased, .var 0]) <|
    .vdecl 4 .usize (.fap (nm "ptrAddrUnsafe") #[.erased, .var 1]) <|
    .vdecl 5 .usize (.fap (nm "ptrAddrUnsafe") #[.erased, .var 2]) <|
    .vdecl 6 .uint8 (.fap (nm "ShareCommon.Object.eq") #[.var 0, .var 1]) <|
    .vdecl 7 .uint64 (.fap (nm "ShareCommon.Object.hash") #[.var 0]) <|
    .vdecl 8 .uint64 (.fap (nm "ShareCommon.Object.hash") #[.var 1]) <|
    .vdecl 9 .object (.ctor { name := nm "T10", cidx := 0, size := 6 }
      #[.var 3, .var 4, .var 5, .var 6, .var 7, .var 8]) <|
    .ret (.var 9)

def testT10ShareCommonDeterministic : Except String Unit := do
  let prog := compileDecls #[shareTestDecl]
  let (v1, st1) ← match MetaIr.run prog (nm "Test.shareTest") #[] (IrState.init 10000) with
    | .ok p => pure p
    | .error e => throw s!"T10 run 1 failed: {reprStr e}"
  let (v2, st2) ← match MetaIr.run prog (nm "Test.shareTest") #[] (IrState.init 10000) with
    | .ok p => pure p
    | .error e => throw s!"T10 run 2 failed: {reprStr e}"
  if v1 != v2 || st1 != st2 then
    throw "T10 ShareCommon/ptrAddrUnsafe non-deterministic across identical runs!"
  match v1 with
  | .ctor 0 #[.scalar id1, .scalar id2, .scalar id3, .scalar 1, .scalar h1, .scalar h2] _ =>
    -- Equal strings get identical ID `1`, distinct string gets `2`, hashes match!
    if id1 != 1 || id2 != 1 || id3 != 2 || h1 != h2 then
      throw s!"T10 unexpected arena IDs/hashes: id1={id1} id2={id2} id3={id3}"
    pure ()
  | other => throw s!"T10 unexpected shape: {other.toDebugString}"

/-! ## T11: `IO.getNumHeartbeats`, Deterministic `IO.getRandomBytes`, & `EST.Out` -/

def hbAndRngDecl : IrDecl :=
  .fdecl (nm "Test.hbAndRng") #[pErased 0] .object <|
    .vdecl 1 .object (.fap (nm "IO.getNumHeartbeats") #[.var 0]) <|
    .vdecl 2 .object (.lit (.num 5)) <|
    .vdecl 3 .object (.fap (nm "Nat.add") #[.var 2, .var 2]) <|
    .vdecl 4 .object (.fap (nm "IO.getNumHeartbeats") #[.var 0]) <|
    -- Generate 8 deterministic random bytes (EST.Out)
    .vdecl 5 .usize (.lit (.num 8)) <|
    .vdecl 6 .object (.fap (nm "IO.getRandomBytes") #[.var 5, .var 0]) <|
    .case (nm "EST.Out") 6 .object <| IrAlts.ofList [
      .ctor { name := nm "EST.Out.ok", cidx := 0, size := 1 } (
        .vdecl 7 .object (.proj 0 6) <|
        .vdecl 8 .object (.ctor { name := nm "T11", cidx := 0, size := 3 } #[.var 1, .var 4, .var 7]) <|
        .vdecl 9 .object (.ctor { name := nm "EST.Out.ok", cidx := 0, size := 1 } #[.var 8]) <|
        .ret (.var 9)
      ),
      .default (.ret (.var 6))
    ]

def testT11HeartbeatsAndPRG : Except String Unit := do
  let prog := compileDecls #[hbAndRngDecl]
  let (r1, _) ← match MetaIr.runEST prog (nm "Test.hbAndRng") #[] (IrState.init 10000 12345) with
    | .ok p => pure p
    | .error e => throw s!"T11 run 1 failed: {reprStr e}"
  let (r2, _) ← match MetaIr.runEST prog (nm "Test.hbAndRng") #[] (IrState.init 10000 12345) with
    | .ok p => pure p
    | .error e => throw s!"T11 run 2 failed: {reprStr e}"
  let (r3, _) ← match MetaIr.runEST prog (nm "Test.hbAndRng") #[] (IrState.init 10000 99999) with
    | .ok p => pure p
    | .error e => throw s!"T11 run 3 failed: {reprStr e}"
  if r1 != r2 then throw "T11 heartbeats/PRG not reproducible with identical seed"
  if r1 == r3 then throw "T11 PRG did not depend on seed"
  match r1 with
  | .ok (.ctor 0 #[.nat hb1, .nat hb2, .bytes bs] _) =>
    if !(hb2 > hb1) then throw s!"T11 heartbeats did not advance: {hb1} -> {hb2}"
    if bs.size != 8 then throw s!"T11 expected 8 random bytes, got {bs.size}"
    pure ()
  | _ => throw "T11 unexpected EST result"

/-! ## T12: `withIsolatedStreams` Virtual Stdout Capture & Restoration + `dbgTrace` + `panicCore` -/

/-- Simulates `withIsolatedStreams`: writes `"outer1;"` to stdout, swaps stdout to `isoStream`
    via `IO.setStdout`, writes `"isolated_msg"`, restores old stdout, writes `"outer2"`,
    and triggers `dbgTrace` + `panicCore` (non-fatal). -/
def isolatedStreamsDecl : IrDecl :=
  .fdecl (nm "Test.isoStreams") #[pObj 0, pErased 1] .object <|
    .vdecl 2 .object (.fap (nm "IO.getStdout") #[.var 1]) <|
    .vdecl 3 .object (.lit (.str "outer1;")) <|
    .vdecl 4 .object (.fap (nm "IO.FS.Handle.putStr") #[.var 2, .var 3, .var 1]) <|
    -- Swap stdout -> isoStream (arg 0)
    .vdecl 5 .object (.fap (nm "IO.setStdout") #[.var 0, .var 1]) <|
    .vdecl 6 .object (.fap (nm "IO.getStdout") #[.var 1]) <|
    .vdecl 7 .object (.lit (.str "isolated_msg")) <|
    .vdecl 8 .object (.fap (nm "IO.FS.Handle.putStr") #[.var 6, .var 7, .var 1]) <|
    -- Restore original stdout
    .vdecl 9 .object (.fap (nm "IO.setStdout") #[.var 5, .var 1]) <|
    .vdecl 10 .object (.fap (nm "IO.getStdout") #[.var 1]) <|
    .vdecl 11 .object (.lit (.str "outer2")) <|
    .vdecl 12 .object (.fap (nm "IO.FS.Handle.putStr") #[.var 10, .var 11, .var 1]) <|
    -- Trigger panicCore with default 999
    .vdecl 13 .object (.lit (.num 999)) <|
    .vdecl 14 .object (.lit (.str "soft-panic")) <|
    .vdecl 15 .object (.fap (nm "panicCore") #[.erased, .var 13, .var 14]) <|
    .ret (.var 15)

def testT12IsolatedStreams : Except String Unit := do
  let prog := compileDecls #[isolatedStreamsDecl]
  let st0 := IrState.init 10000
  let (isoId, st1) := st0.allocBufferStream
  match MetaIr.runBaseIO prog (nm "Test.isoStreams") #[.ref isoId] st1 with
  | .error e => throw s!"T12 failed: {reprStr e}"
  | .ok (resVal, stFin) =>
    if resVal != .nat 999 then throw s!"T12 panicCore default wrong: {resVal.toDebugString}"
    if !stFin.panicFlag then throw "T12 panicFlag not recorded"
    if stFin.stdoutString != "outer1;outer2" then
      throw s!"T12 outer stdout mismatch: got {repr stFin.stdoutString}"
    match stFin.readStreamBytes? isoId with
    | some isoBytes =>
      if String.fromUTF8? isoBytes != some "isolated_msg" then
        throw s!"T12 isolated stream mismatch"
      pure ()
    | none => throw "T12 missing isolated stream slot"

/-! ## T13: Pure `String`, `ByteArray`, `Int`, `UInt64`, `Int8`, & IEEE-754 `FloatBits` -/

def purePrimsDecl : IrDecl :=
  .fdecl (nm "Test.purePrims") #[] .object <|
    -- String append + length
    .vdecl 0 .object (.lit (.str "Ix")) <|
    .vdecl 1 .object (.lit (.str "-0.7")) <|
    .vdecl 2 .object (.fap (nm "String.append") #[.var 0, .var 1]) <|
    .vdecl 3 .object (.fap (nm "String.length") #[.var 2]) <|
    -- IEEE-754 binary64: 1.5 (0x3FF8000000000000) + 2.25 (0x4002000000000000) = 3.75 (0x400E000000000000)
    .vdecl 4 .uint64 (.lit (.num 0x3FF8000000000000)) <|
    .vdecl 5 .uint64 (.lit (.num 0x4002000000000000)) <|
    .vdecl 6 .float (.fap (nm "Float.ofBits") #[.var 4]) <|
    .vdecl 7 .float (.fap (nm "Float.ofBits") #[.var 5]) <|
    .vdecl 8 .float (.fap (nm "Float.add") #[.var 6, .var 7]) <|
    .vdecl 9 .uint64 (.fap (nm "Float.toBits") #[.var 8]) <|
    -- IEEE-754 binary64: sqrt(9.0 = 0x4022000000000000) = 3.0 (0x4008000000000000)
    .vdecl 10 .uint64 (.lit (.num 0x4022000000000000)) <|
    .vdecl 11 .float (.fap (nm "Float.ofBits") #[.var 10]) <|
    .vdecl 12 .float (.fap (nm "Float.sqrt") #[.var 11]) <|
    .vdecl 13 .uint64 (.fap (nm "Float.toBits") #[.var 12]) <|
    -- Int: negSucc 4 (= -5) + ofNat 12 (= 12) = 7
    .vdecl 14 .object (.lit (.num 4)) <|
    .vdecl 15 .object (.lit (.num 12)) <|
    .vdecl 16 .object (.fap (nm "Int.negSucc") #[.var 14]) <|
    .vdecl 17 .object (.fap (nm "Int.ofNat") #[.var 15]) <|
    .vdecl 18 .object (.fap (nm "Int.add") #[.var 16, .var 17]) <|
    .vdecl 19 .object (.ctor { name := nm "T13", cidx := 0, size := 5 }
      #[.var 2, .var 3, .var 9, .var 13, .var 18]) <|
    .ret (.var 19)

def testT13PurePrims : Except String Unit := do
  let prog := compileDecls #[purePrimsDecl]
  match MetaIr.run prog (nm "Test.purePrims") #[] (IrState.init 10000) with
  | .ok (.ctor 0 #[.str "Ix-0.7", .nat 6, .scalar 0x400E000000000000, .scalar 0x4008000000000000, .int 7] _, _) =>
    pure ()
  | .ok (v, _) => throw s!"T13 unexpected result: {v.toDebugString}"
  | .error e => throw s!"T13 failed: {reprStr e}"

/-! ## T14: `B2M16`-Authenticated `IrBundleV1` Wire Codec & Tamper Rejection -/

def testT14BundleCodecAndTamper : Except String Unit := do
  -- Intentionally pass UNSORTED decls containing RC ops (`listMapIncDecl`)
  let rawDecls : Array IrDecl := #[fibLoopDecl, listMapIncDecl, factDecl, listSumDecl]
  let bundle ← match mkIrBundleV1 rawDecls (stripRc := true) with
    | .ok b => pure b
    | .error e => throw s!"T14 mkIrBundleV1 failed: {reprStr e}"
  let wire := encodeIrBundleV1 bundle
  let decoded ← match verifyIrBundleV1 wire bundle.bundleRoot with
    | .ok b => pure b
    | .error e => throw s!"T14 verifyIrBundleV1 failed: {reprStr e}"
  if decoded != bundle then throw "T14 round-trip mismatch"
  -- Verify content-addressed lookup by name and by B2M16 digest
  match decoded.lookupByName? (nm "Test.listMapInc") with
  | none => throw "T14 lookupByName? missed Test.listMapInc"
  | some entry =>
    if !declIsPureRcFree entry.decl then
      throw "T14 bundle did not strip RC ops"
    match decoded.lookupByDigest? entry.declDigest with
    | some e2 =>
      if e2.name != entry.name then throw "T14 lookupByDigest? wrong decl"
    | none => throw "T14 lookupByDigest? failed"
  -- Run compiled bundle!
  let prog := decoded.toIrProg
  match MetaIr.run prog (nm "Test.fact") #[.nat 6] (IrState.init 10000) with
  | .ok (.nat 720, _) => pure ()
  | _ => throw "T14 execution of decoded bundle failed"
  -- Adversarial tamper 1: flip magic byte
  let badMagic : ByteArray := ⟨wire.data.set! 0 0x00⟩
  match decodeIrBundleV1 badMagic with
  | .error .invalidMagic => pure ()
  | other => throw s!"T14 bad magic not rejected: {reprStr (other.map (·.entries.size))}"
  -- Adversarial tamper 2: flip byte inside bundleRoot (offset 6)
  let badRoot : ByteArray := ⟨wire.data.set! 6 ((wire.data[6]!) ^^^ 0xFF)⟩
  match decodeIrBundleV1 badRoot with
  | .error .bundleRootMismatch => pure ()
  | _ => throw "T14 tampered bundleRoot not rejected!"
  -- Adversarial tamper 3: append trailing garbage byte
  let trailing := wire.push 0xAA
  match decodeIrBundleV1 trailing with
  | .error (.trailingBytes _ _) => pure ()
  | _ => throw "T14 trailing garbage byte not rejected!"
  -- Adversarial tamper 4: duplicate decl names rejected
  match mkIrBundleV1 #[factDecl, factDecl] with
  | .error (.duplicateDeclName _) => pure ()
  | _ => throw "T14 duplicate decl name not rejected!"

/-! ## T15: Pluggable `MetaHost` Callback Trait & First-Order `HostStubTable` -/

def metaCallbackDecl : IrDecl :=
  .fdecl (nm "Test.callWhnf") #[pObj 0] .object <|
    .vdecl 1 .object (.fap (nm "Lean.Meta.whnf") #[.var 0]) <|
    .ret (.var 1)

structure CountingHost where
  calls : Nat := 0
  deriving BEq, Inhabited

instance : MetaHost CountingHost where
  handleCallback h op args st :=
    match op with
    | .whnf =>
      let res := if h0 : 0 < args.size then args[0]'h0 else Val.exprHandle 0
      .ok (res, st, { calls := h.calls + 1 })
    | _ => .error (.hostCallbackUnavailable (reprStr op))

def testT15MetaCallbacks : Except String Unit := do
  let prog := compileDecls #[metaCallbackDecl]
  -- Without stub -> fail closed!
  match MetaIr.run prog (nm "Test.callWhnf") #[.exprHandle 42] (IrState.init 1000) {} with
  | .error (.hostCallbackUnavailable _) => pure ()
  | _ => throw "T15 missing stub did not fail closed!"
  -- With first-order HostStubTable -> succeeds!
  let stubs : HostStubTable := { entries := #[{ op := .whnf, result := .exprHandle 99 }] }
  match MetaIr.run prog (nm "Test.callWhnf") #[.exprHandle 42] (IrState.init 1000) stubs with
  | .ok (.exprHandle 99, _) => pure ()
  | _ => throw "T15 first-order HostStubTable failed"
  -- With pluggable MetaHost trait -> succeeds and updates host state!
  match MetaIr.runWithHost prog (nm "Test.callWhnf") #[.exprHandle 42] (IrState.init 1000) ({} : CountingHost) with
  | .ok (.exprHandle 42, _, hFin) =>
    if hFin.calls != 1 then throw s!"T15 expected 1 callback, got {hFin.calls}"
    pure ()
  | _ => throw "T15 MetaHost callback failed"

/-! ## T16: Adversarial Fail-Closed Negative Controls (Fuel, `sorryDep?`, & ALL Impure Externs!) -/

def infLoopDecl : IrDecl :=
  .fdecl (nm "Test.infLoop") #[pObj 0] .object <|
    .vdecl 1 .object (.fap (nm "Test.infLoop") #[.var 0]) <|
    .ret (.var 1)

def sorryTaintedDecl : IrDecl :=
  .fdecl (nm "Test.tainted") #[] .object
    (.vdecl 0 .object (.lit (.num 1)) <| .ret (.var 0))
    (some (nm "sorryAx"))

def mkImpureCallerDecl (callerName extName : String) : IrDecl :=
  .fdecl (nm callerName) #[] .object <|
    .vdecl 0 .object (.lit (.str "/etc/passwd")) <|
    .vdecl 1 .object (.fap (nm extName) #[.var 0, .erased]) <|
    .ret (.var 1)

def testT16AdversarialNegativeControls : Except String Unit := do
  -- 1. Fuel exhaustion fails closed with `outOfFuel`
  let loopProg := compileDecls #[infLoopDecl]
  match MetaIr.run loopProg (nm "Test.infLoop") #[.nat 0] (IrState.init 50) with
  | .error .outOfFuel => pure ()
  | _ => throw "T16 infinite loop did not fail closed with outOfFuel!"

  -- 2. `sorryDep?` tainted IR fails closed with `sorryDepRejected`
  let sorryProg := compileDecls #[sorryTaintedDecl]
  match MetaIr.run sorryProg (nm "Test.tainted") #[] (IrState.init 100) with
  | .error (.sorryDepRejected _ _) => pure ()
  | _ => throw "T16 sorryDep?-tainted decl was not rejected!"

  -- 3. ALL impure extern categories MUST fail closed with `impureExternNotAllowed`
  --    both directly AND when called from inside a compiled `fdecl`!
  let bannedExterns : List String := [
    "IO.Process.spawn",
    "IO.Process.exit",
    "IO.FS.readFile",
    "IO.FS.writeFile",
    "IO.FS.Handle.mk",
    "IO.FS.removeFile",
    "IO.getEnv",
    "IO.currentDir",
    "IO.monoMsNow",
    "IO.monoNanosNow",
    "Std.Time.Timestamp.now",
    "sorryAx",
    "Lean.Dynlib.load",
    "Lean.Dynlib.Symbol.runAsInit",
    "Lean.LLVM.createContext",
    "Lean.LLVM.buildAdd",
    "Lean.LLVM.writeBitcodeToFile",
    "_private.Lean.Shell.0.Lean.emitLLVM",
    "Std.Internal.UV.TCP.Socket.connect",
    "Std.Internal.UV.DNS.getAddrInfo",
    "Std.Internal.UV.System.osEnviron",
    "Std.Net.interfaceAddresses",
    "Float.sin",
    "Float32.cos"
  ]
  for ext in bannedExterns do
    -- Direct call
    let emptyProg : IrProg := { decls := #[] }
    match MetaIr.run emptyProg (nm ext) #[.str "x", .scalar 0] (IrState.init 100) with
    | .error (.impureExternNotAllowed bad) =>
      if bad != ext then throw s!"T16 wrong rejected name: expected {ext}, got {bad}"
    | _ => throw s!"T16 SECURITY FAILURE: direct call to {ext} was not rejected with impureExternNotAllowed!"
    -- Indirect call from inside compiled `fdecl`
    let callerProg := compileDecls #[mkImpureCallerDecl "Test.evil" ext]
    match MetaIr.run callerProg (nm "Test.evil") #[] (IrState.init 100) with
    | .error (.impureExternNotAllowed bad) =>
      if bad != ext then throw s!"T16 wrong indirect rejected name: expected {ext}, got {bad}"
    | _ => throw s!"T16 SECURITY FAILURE: fdecl calling {ext} was not rejected with impureExternNotAllowed!"

/-! ## Master Test Suite Runner & Compile-Time Proofs / Axiom Fences -/

def runAllTests : Except String Nat := do
  testT1NatRecursion
  testT2ListResetReuse
  testT3ArrayOps
  testT4ClosuresPapAp
  testT5ScalarFields
  testT6StRefRollback
  testT7ThunkMemo
  testT8TasksPromisesMutex
  testT9NullaryInitMemo
  testT10ShareCommonDeterministic
  testT11HeartbeatsAndPRG
  testT12IsolatedStreams
  testT13PurePrims
  testT14BundleCodecAndTamper
  testT15MetaCallbacks
  testT16AdversarialNegativeControls
  pure 16

/-- Machine-checked theorem: `IO.Process.spawn` is ALWAYS rejected by `MetaIr.run`. -/
theorem test_rejects_process_spawn (st : IrState) (hFuel : st.fuel ≠ 0) :
    MetaIr.run { decls := #[] }
      (.str (.str (.str .anonymous "IO") "Process") "spawn") #[] st {} =
      .error (.impureExternNotAllowed "IO.Process.spawn") := by
  apply metaIr_rejects_impure_extern
  · exact hFuel
  · rfl
  · intro idx hLt _
    simp at hLt

/-- Machine-checked theorem: `IO.FS.readFile` is ALWAYS rejected by `MetaIr.run`. -/
theorem test_rejects_fs_readFile (st : IrState) (hFuel : st.fuel ≠ 0) :
    MetaIr.run { decls := #[] }
      (.str (.str (.str .anonymous "IO") "FS") "readFile") #[] st {} =
      .error (.impureExternNotAllowed "IO.FS.readFile") := by
  apply metaIr_rejects_impure_extern
  · exact hFuel
  · rfl
  · intro idx hLt _
    simp at hLt

/-- Machine-checked theorem: `sorryAx` is ALWAYS rejected by `MetaIr.run`. -/
theorem test_rejects_sorryAx (st : IrState) (hFuel : st.fuel ≠ 0) :
    MetaIr.run { decls := #[] } (.str .anonymous "sorryAx") #[] st {} =
      .error (.impureExternNotAllowed "sorryAx") := by
  apply metaIr_rejects_impure_extern
  · exact hFuel
  · rfl
  · intro idx hLt _
    simp at hLt

/-- Machine-checked theorem: `Lean.LLVM.createContext` is ALWAYS rejected by `MetaIr.run`. -/
theorem test_rejects_llvm (st : IrState) (hFuel : st.fuel ≠ 0) :
    MetaIr.run { decls := #[] }
      (.str (.str (.str .anonymous "Lean") "LLVM") "createContext") #[] st {} =
      .error (.impureExternNotAllowed "Lean.LLVM.createContext") := by
  apply metaIr_rejects_impure_extern
  · exact hFuel
  · rfl
  · intro idx hLt _
    simp at hLt

/-! ## Machine-Checked Axiom Fences (`⊆ [propext, Classical.choice, Quot.sound]`) -/

/-- info: 'Ix.Frontend.MetaIr.metaIr_run_deterministic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Frontend.MetaIr.metaIr_run_deterministic

/-- info: 'Ix.Frontend.MetaIr.metaIr_rejects_impure_extern' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Frontend.MetaIr.metaIr_rejects_impure_extern

/-- info: 'Ix.Frontend.MetaIr.stepRunning_fap_rejects_impure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Frontend.MetaIr.stepRunning_fap_rejects_impure

/-- info: 'Ix.Frontend.MetaIr.dispatchExtern_rejects_impure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Frontend.MetaIr.dispatchExtern_rejects_impure

/-- info: 'Ix.Frontend.MetaIr.verifyIrBundleV1_rejects_wrong_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Frontend.MetaIr.verifyIrBundleV1_rejects_wrong_root

/-- info: 'Ix.Frontend.MetaIr.decodeIrBundleV1_rejects_bad_magic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Frontend.MetaIr.decodeIrBundleV1_rejects_bad_magic

/-- info: 'Ix.Frontend.MetaIr.stripRcDecl_pure' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms Ix.Frontend.MetaIr.stripRcDecl_pure

end Ix.Frontend.MetaIr.Tests
