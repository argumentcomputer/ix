import IxCCAiur.Mutable.Lower
import Aiur.Mutable.Export
import Aiur.Mutable.Circuit.Compile

set_option autoImplicit false
set_option backward.do.legacy false

/-! # End-to-End Perceus/FBIP Benchmarks for Mutable Aiur (`IxCCAiur.Mutable.Examples`)

Concrete `IxCC.Fir.Program` benchmarks compiled end-to-end through `compileFirToMutable`
(`IxCC.Own.Plain.Live.liveMapDeep` + fail-closed `IxCC.Own.Plain.checkOwnedAuto` +
`lowerOwnPlain` with `PrimSpec`'s 31-bit pure `no_memoize` primitives):

1. **Zero memoization & zero immutable pointers:** every lowered function uses the
   append-only push log (`isMutable = true ∨ noMemoize = true`) and contains zero `.store`/`.load`
   instructions (`noImmutablePtrs func.body = true`).
2. **Benchmark 1 — FBIP in-place list pipeline (`fbipListFir`):**
   - `main0(n)`: `sumList (revList (mapInc (mkList n)))` — Perceus `.reset`/`.reuse` fires in
     both `mapInc` and `revGo`, keeping `ram.length = n + 1` (1 root free-list cell + `n` list
     cells vs `3*n + 1` without FBIP; 0 new allocations in `mapInc` and `revList`).
   - `main1(n)`: builds list A, maps `+1` in-place, sums & drops A onto the intrusive free list,
     rebuilds list B popping every cell from the free list (0 new allocations), reverses B
     in-place (0 new allocations), sums & drops B — 4 list constructions in just `n` physical
     RAM cells (`ram.length = n + 1`).
3. **Benchmark 2 — Shared vs unique dynamic reuse (`sharedReuseFir`):**
   shares `xs` (`rc = 2`), maps once (dynamic `rc > 1` fallback allocates `n` fresh cells while
   decrementing `xs` back to `rc = 1`), maps a second time (dynamic `rc == 1` reuses `xs`
   in-place), drops both lists onto the free list, then rebuilds `ws` from the free list —
   4 lists in `2*n` physical RAM cells (`ram.length = 2*n + 1`).
4. **Benchmark 3 — Pure numeric recursion (`fibFir`):**
   exercises `PrimSpec`'s `no_memoize` 31-bit helpers (`p_ble`, `p_sub`, `p_add`, `p_range31` +
   `u8_range`/`u7_range` tables) with 0 heap allocations (`ram.length = 1`).
5. **Rust-compatible Goldilocks v3 `.ixa` + JSON export (`fbipListBytecode`,
   `fbipListIxaBytes`, `fbipListJson`, `writeFbipFixture`)** and `Aiur.Mutable.Circuit.compile`.
-/

namespace IxCCAiur.Mutable.Examples

open Aiur.Mutable
open IxCC.Fir
open IxCC.Key (CtorKey)

/-! ## Shared Constructor Table (`Nat`, `Bool`, `List`) -/

def kNatZero : CtorKey := .src 0
def kNatSucc : CtorKey := .src 1
def kBoolFalse : CtorKey := .src 2
def kBoolTrue : CtorKey := .src 3
def kListNil : CtorKey := .src 4
def kListCons : CtorKey := .src 5

def sharedCtors : List IxCC.Lam.CtorInfo := [
  { key := kNatZero, tag := 0, arity := 0 },
  { key := kNatSucc, tag := 1, arity := 1 },
  { key := kBoolFalse, tag := 0, arity := 0 },
  { key := kBoolTrue, tag := 1, arity := 0 },
  { key := kListNil, tag := 0, arity := 0 },
  { key := kListCons, tag := 1, arity := 2 }
]

def sharedKnown : IxCC.Lam.Known := {
  natZero := some kNatZero
  natSucc := some kNatSucc
  boolFalse := some kBoolFalse
  boolTrue := some kBoolTrue
  listNil := some kListNil
  listCons := some kListCons
}

def cNil : CtorInfo :=
  { key := kListNil, tag := 0, nobj := 0, fieldKinds := [] }

def cCons : CtorInfo :=
  { key := kListCons, tag := 1, nobj := 2, fieldKinds := [.shared, .shared] }

/-! ## Reusable `Fir.Fun` Building Blocks -/

/-- `f0(n) = if n = 0 then [] else n :: f0(n - 1)` — builds `[n, n-1, ..., 1]`. -/
def fnMkList : Fun :=
  { key := .const 0 []
    params := [(0, .tobj)]
    vars := 5
    joins := 0
    body :=
      .case 0 [
        .mk kNatZero (.bind 1 (.ctor cNil []) (.ret (.var 1))),
        .mk kNatSucc
          (.bind 2 (.proj 0 kNatSucc 0)
            (.bind 3 (.call 0 [.var 2])
              (.bind 4 (.ctor cCons [.var 0, .var 3])
                (.ret (.var 4)))))
      ] none }

/-- `f1(xs) = match xs | [] => [] | h :: t => (h + 1) :: f1(t)` (Perceus FBIP reuse). -/
def fnMapInc : Fun :=
  { key := .const 1 []
    params := [(0, .tobj)]
    vars := 7
    joins := 0
    body :=
      .case 0 [
        .mk kListNil (.bind 1 (.ctor cNil []) (.ret (.var 1))),
        .mk kListCons
          (.bind 2 (.proj 0 kListCons 0)
            (.bind 3 (.proj 0 kListCons 1)
              (.bind 4 (.prim .natAdd [.var 2, .lit (.nat 1)])
                (.bind 5 (.call 1 [.var 3])
                  (.bind 6 (.ctor cCons [.var 4, .var 5])
                    (.ret (.var 6)))))))
      ] none }

/-- `f2(xs, acc) = match xs | [] => acc | h :: t => f2(t, h :: acc)` (Perceus FBIP reuse). -/
def fnRevGo : Fun :=
  { key := .const 2 []
    params := [(0, .tobj), (1, .tobj)]
    vars := 5
    joins := 0
    body :=
      .case 0 [
        .mk kListNil (.ret (.var 1)),
        .mk kListCons
          (.bind 2 (.proj 0 kListCons 0)
            (.bind 3 (.proj 0 kListCons 1)
              (.bind 4 (.ctor cCons [.var 2, .var 1])
                (.tcall 2 [.var 3, .var 4]))))
      ] none }

/-- `f3(xs) = revGo(xs, [])`. -/
def fnRevList : Fun :=
  { key := .const 3 []
    params := [(0, .tobj)]
    vars := 2
    joins := 0
    body :=
      .bind 1 (.ctor cNil [])
        (.tcall 2 [.var 0, .var 1]) }

/-- `sumList(xs)` via a recursive join point accumulating into `acc` and freeing every cell. -/
def fnSumList (keyId : Nat) : Fun :=
  { key := .const keyId []
    params := [(0, .tobj)]
    vars := 6
    joins := 1
    body :=
      .jp 0 [1, 2] true
        (.case 1 [
          .mk kListNil (.ret (.var 2)),
          .mk kListCons
            (.bind 3 (.proj 1 kListCons 0)
              (.bind 4 (.proj 1 kListCons 1)
                (.bind 5 (.prim .natAdd [.var 2, .var 3])
                  (.jmp 0 [.var 4, .var 5]))))
        ] none)
        (.jmp 0 [.var 0, .lit (.nat 0)]) }

/-! ## Benchmark 1 — FBIP In-Place List Pipeline (`fbipListFir`) -/

/-- `f5(n) = sumList (revList (mapInc (mkList n)))`. -/
def fnFbipMain0 : Fun :=
  { key := .const 5 []
    params := [(0, .tobj)]
    vars := 4
    joins := 0
    body :=
      .bind 1 (.call 0 [.var 0])
        (.bind 2 (.call 1 [.var 1])
          (.bind 3 (.call 3 [.var 2])
            (.tcall 4 [.var 3]))) }

/-- `f6(n)`: build list A = `mkList n`, map `+1` in-place, sum & drop A (pushing all `n` cells
onto the free list), rebuild list B = `mkList n` (popping all `n` cells from the free list),
reverse B in-place, sum & drop B, and return `sumA + sumB`. -/
def fnFbipMain1 : Fun :=
  { key := .const 6 []
    params := [(0, .tobj)]
    vars := 8
    joins := 0
    body :=
      .bind 1 (.call 0 [.var 0])
        (.bind 2 (.call 1 [.var 1])
          (.bind 3 (.call 4 [.var 2])
            (.bind 4 (.call 0 [.var 0])
              (.bind 5 (.call 3 [.var 4])
                (.bind 6 (.call 4 [.var 5])
                  (.bind 7 (.prim .natAdd [.var 3, .var 6])
                    (.ret (.var 7)))))))) }

def fbipListFir : Program :=
  { funs := IxCC.Src.NatMap.ofList
      [ (0, fnMkList)
      , (1, fnMapInc)
      , (2, fnRevGo)
      , (3, fnRevList)
      , (4, fnSumList 4)
      , (5, fnFbipMain0)
      , (6, fnFbipMain1) ]
    size := 7
    exports := [5, 6]
    ctors := sharedCtors
    known := sharedKnown }

/-! ## Benchmark 2 — Shared vs Unique Dynamic Reuse (`sharedReuseFir`) -/

/-- `f3(n)`:
1. `xs = mkList n` (`n` fresh cells)
2. `ys = mapInc xs` (`xs` shared with `rc = 2` → dynamic fallback allocates `n` fresh cells and
   decrements `xs` back to `rc = 1`)
3. `zs = mapInc xs` (`xs` now unique with `rc = 1` → dynamic reuse overwrites `xs` in-place!)
4. `sumList ys`, `sumList zs` (both push all `2*n` cells onto the free list)
5. `ws = mkList n` (pops `n` cells from the free list with 0 new allocations)
6. returns `sumList ys + sumList zs + sumList ws`. -/
def fnSharedReuseMain : Fun :=
  { key := .const 3 []
    params := [(0, .tobj)]
    vars := 10
    joins := 0
    body :=
      .bind 1 (.call 0 [.var 0])
        (.bind 2 (.call 1 [.var 1])
          (.bind 3 (.call 1 [.var 1])
            (.bind 4 (.call 2 [.var 2])
              (.bind 5 (.call 2 [.var 3])
                (.bind 6 (.call 0 [.var 0])
                  (.bind 7 (.call 2 [.var 6])
                    (.bind 8 (.prim .natAdd [.var 4, .var 5])
                      (.bind 9 (.prim .natAdd [.var 8, .var 7])
                        (.ret (.var 9)))))))))) }

def sharedReuseFir : Program :=
  { funs := IxCC.Src.NatMap.ofList
      [ (0, fnMkList)
      , (1, fnMapInc)
      , (2, fnSumList 2)
      , (3, fnSharedReuseMain) ]
    size := 4
    exports := [3]
    ctors := sharedCtors
    known := sharedKnown }

/-! ## Benchmark 3 — Pure Numeric Recursion (`fibFir`) -/

/-- `f0(n)`: standard recursive Fibonacci using `natBle`, `natSub`, and `natAdd`. -/
def fnFib : Fun :=
  { key := .const 0 []
    params := [(0, .tobj)]
    vars := 7
    joins := 0
    body :=
      .bind 1 (.prim .natBle [.var 0, .lit (.nat 1)])
        (.case 1 [
          .mk kBoolTrue (.ret (.var 0)),
          .mk kBoolFalse
            (.bind 2 (.prim .natSub [.var 0, .lit (.nat 1)])
              (.bind 3 (.call 0 [.var 2])
                (.bind 4 (.prim .natSub [.var 0, .lit (.nat 2)])
                  (.bind 5 (.call 0 [.var 4])
                    (.bind 6 (.prim .natAdd [.var 3, .var 5])
                      (.ret (.var 6)))))))
        ] none) }

def fibFir : Program :=
  { funs := IxCC.Src.NatMap.ofList [(0, fnFib)]
    size := 1
    exports := [0]
    ctors := sharedCtors
    known := sharedKnown }

/-! ## Inspection & Evaluation Helpers -/

mutual
def hasResetWith (uniq : Option Bool) : IxCC.Own.Plain.Code → Bool
  | .reset _ _ _ _ u k =>
    (match uniq with | none => true | some b => u == b) || hasResetWith uniq k
  | .act _ k | .bind _ _ k | .reuse _ _ _ _ _ k | .dropSlot _ k | .ensureUnique _ _ k =>
    hasResetWith uniq k
  | .jp _ _ _ _ b k => hasResetWith uniq b || hasResetWith uniq k
  | .case _ alts d => hasResetWithAlts uniq alts || hasResetWithOpt uniq d
  | .jmp .. | .ret _ | .tcall .. | .trap => false

def hasResetWithAlts (uniq : Option Bool) : List IxCC.Own.Plain.Alt → Bool
  | [] => false
  | .mk _ b :: rest => hasResetWith uniq b || hasResetWithAlts uniq rest

def hasResetWithOpt (uniq : Option Bool) : Option IxCC.Own.Plain.Code → Bool
  | none => false
  | some c => hasResetWith uniq c
end

mutual
def hasReuseWith (uniq : Option Bool) : IxCC.Own.Plain.Code → Bool
  | .reuse _ _ _ _ u k =>
    (match uniq with | none => true | some b => u == b) || hasReuseWith uniq k
  | .act _ k | .bind _ _ k | .reset _ _ _ _ _ k | .dropSlot _ k | .ensureUnique _ _ k =>
    hasReuseWith uniq k
  | .jp _ _ _ _ b k => hasReuseWith uniq b || hasReuseWith uniq k
  | .case _ alts d => hasReuseWithAlts uniq alts || hasReuseWithOpt uniq d
  | .jmp .. | .ret _ | .tcall .. | .trap => false

def hasReuseWithAlts (uniq : Option Bool) : List IxCC.Own.Plain.Alt → Bool
  | [] => false
  | .mk _ b :: rest => hasReuseWith uniq b || hasReuseWithAlts uniq rest

def hasReuseWithOpt (uniq : Option Bool) : Option IxCC.Own.Plain.Code → Bool
  | none => false
  | some c => hasReuseWith uniq c
end

def hasResetAndReuse (c : IxCC.Own.Plain.Code) : Bool :=
  hasResetWith none c && hasReuseWith none c

def hasDynamicResetAndReuse (c : IxCC.Own.Plain.Code) : Bool :=
  hasResetWith (some false) c && hasReuseWith (some false) c

structure RunMetrics where
  output : Nat
  heapLen : Nat
  ramLen : Nat
  deriving DecidableEq, Repr

/-- Compile `F`, verify `typecheck` on `GF` and `checkEntry` for every export, and return
the compiled `(Own.Plain.Program, MutProgram Nat)` pair. -/
def compileAndCheckGF (F : Program) :
    Except String (IxCC.Own.Plain.Program × MutProgram Nat) := do
  let (P, prog) ← compileFirToMutable F
  let fp := prog.toField PrimSpec.GF
  match Aiur.Mutable.typecheck fp with
  | .error e => throw s!"GF typecheck failed: {e}"
  | .ok () => pure ()
  for i in List.range F.exports.length do
    match Aiur.Mutable.checkEntry fp (entryName i) with
    | .error e => throw s!"checkEntry {entryName i} failed: {e}"
    | .ok () => pure ()
  return (P, prog)

/-- Run entry `entryIdx` of a compiled `MutProgram Nat` over `Goldilocks.F` with `PrimSpec.primHints`
and return `(output, heap.length, ram.length)`. -/
def runCompiledEntry (prog : MutProgram Nat) (entryIdx : Nat) (args : List Nat)
    (fuel : Nat := 2000) : Except String RunMetrics := do
  let fp := prog.toField PrimSpec.GF
  let hints := PrimSpec.primHints prog.enums
  let gfArgs : List (MutSourceValue PrimSpec.GF) :=
    args.map fun n => .field (n : PrimSpec.GF)
  match Aiur.Mutable.run fp (entryName entryIdx) gfArgs fuel hints with
  | .error e => throw s!"eval {entryName entryIdx} failed: {repr e}"
  | .ok (.field v, (heap, ram)) =>
    pure { output := ZMod.val v, heapLen := heap.length, ramLen := ram.length }
  | .ok (other, _) => throw s!"unexpected non-field result: {repr other}"

/-! ## Concrete `#guard` Checks — Benchmark 1 (`fbipListFir`) -/

private def fbipStaticChecks : Except String (Bool × Bool × Bool × Bool) := do
  let (P, prog) ← compileAndCheckGF fbipListFir
  let mapIncFbip := match P.bodies.get? 1 with
    | some body => hasResetAndReuse body
    | none => false
  let revGoFbip := match P.bodies.get? 2 with
    | some body => hasResetAndReuse body
    | none => false
  let allPushLog := prog.functions.all fun func => func.isMutable || func.noMemoize
  let noImmPtrs := prog.functions.all fun func => noImmutablePtrs func.body
  return (mapIncFbip, revGoFbip, allPushLog, noImmPtrs)

#guard fbipStaticChecks == .ok (true, true, true, true)

private def fbipRunSuite :
    Except String (RunMetrics × RunMetrics × RunMetrics × RunMetrics) := do
  let (_, prog) ← compileFirToMutable fbipListFir
  let m0_5 ← runCompiledEntry prog 0 [5] 2000
  let m0_8 ← runCompiledEntry prog 0 [8] 2000
  let m1_5 ← runCompiledEntry prog 1 [5] 2000
  let m1_8 ← runCompiledEntry prog 1 [8] 2000
  return (m0_5, m0_8, m1_5, m1_8)

-- main0(5): output = 20, heap = 0, ram = 6 (1 root + 5 list cells vs 16 without FBIP)
-- main0(8): output = 44, heap = 0, ram = 9 (1 root + 8 list cells vs 25 without FBIP)
-- main1(5): output = 35, heap = 0, ram = 6 (4 list lifetimes/transforms in 5 physical cells)
-- main1(8): output = 80, heap = 0, ram = 9 (32 logical Cons nodes in 8 physical cells)
#guard fbipRunSuite == .ok (
  { output := 20, heapLen := 0, ramLen := 6 },
  { output := 44, heapLen := 0, ramLen := 9 },
  { output := 35, heapLen := 0, ramLen := 6 },
  { output := 80, heapLen := 0, ramLen := 9 }
)

/-! ## Concrete `#guard` Checks — Benchmark 2 (`sharedReuseFir`) -/

private def sharedReuseRunCheck : Except String (Bool × RunMetrics) := do
  let (P, prog) ← compileAndCheckGF sharedReuseFir
  let mapIncDynFbip := match P.bodies.get? 1 with
    | some body => hasDynamicResetAndReuse body
    | none => false
  let m ← runCompiledEntry prog 0 [4] 2000
  return (mapIncDynFbip, m)

-- n = 4: sum ys = 14, sum zs = 14, sum ws = 10 -> total = 38; heap = 0; ram = 9 (1 root + 2*4 cells)
#guard sharedReuseRunCheck == .ok (true, { output := 38, heapLen := 0, ramLen := 9 })

/-! ## Concrete `#guard` Checks — Benchmark 3 (`fibFir`) -/

private def fibRunSuite : Except String (RunMetrics × RunMetrics) := do
  let (_, prog) ← compileAndCheckGF fibFir
  let f7 ← runCompiledEntry prog 0 [7] 2000
  let f10 ← runCompiledEntry prog 0 [10] 2000
  return (f7, f10)

-- fib(7) = 13, fib(10) = 55, heap = 0, ram = 1 (only the root fl cell, 0 heap object allocations)
#guard fibRunSuite == .ok (
  { output := 13, heapLen := 0, ramLen := 1 },
  { output := 55, heapLen := 0, ramLen := 1 }
)

/-! ## Bytecode, `.ixa`, JSON Export & Circuit Compilation -/

def fbipListBytecode : Except String (MutBytecode PrimSpec.GF) := do
  let (_, prog) ← compileFirToMutable fbipListFir
  Aiur.Mutable.compileBytecode (prog.toField PrimSpec.GF) [entryName 0, entryName 1]

def fbipListIxaBytes : Except String ByteArray := do
  let bc ← fbipListBytecode
  Aiur.Mutable.encodeProgramBytes bc Aiur.Library.U32.Goldilocks.modulus ZMod.val

def fbipListJson : Except String String := do
  let bc ← fbipListBytecode
  Aiur.Mutable.toJsonString bc Aiur.Library.U32.Goldilocks.modulus ZMod.val

private def fbipExportCheck : Except String Bool := do
  let bc ← fbipListBytecode
  let ixa ← Aiur.Mutable.encodeProgramBytes bc Aiur.Library.U32.Goldilocks.modulus ZMod.val
  let json ← Aiur.Mutable.toJsonString bc Aiur.Library.U32.Goldilocks.modulus ZMod.val
  let magicOk := ixa.size > 8 && ixa.extract 0 8 == Aiur.Artifact.packageMagic
  let versionOk := Aiur.Mutable.mutBytecodeVersion bc == 3
  let flagsOk := bc.functions.all fun func => func.isMutable || func.noMemoize
  let entriesOk := bc.entries.map Prod.fst == [entryName 0, entryName 1]
  let jsonOk := json.length > 0 && json.startsWith "{"
  return magicOk && versionOk && flagsOk && entriesOk && jsonOk

#guard fbipExportCheck == .ok true

private def fbipCircuitCompileCheck : Except String Bool := do
  let (_, prog) ← compileFirToMutable fbipListFir
  match Aiur.Mutable.Circuit.compile (prog.toField PrimSpec.GF) with
  | .error e => throw s!"fbipListFir Circuit.compile failed: {repr e}"
  | .ok sys =>
    pure (sys.chips.length == prog.functions.length &&
      sys.chips.all fun chip => chip.isMutable || chip.noMemoize)

#guard fbipCircuitCompileCheck == .ok true

private def fibCircuitCompileCheck : Except String Bool := do
  let (_, prog) ← compileFirToMutable fibFir
  match Aiur.Mutable.Circuit.compile (prog.toField PrimSpec.GF) with
  | .error e => throw s!"fibFir Circuit.compile failed: {repr e}"
  | .ok sys =>
    pure (sys.chips.length == prog.functions.length &&
      sys.chips.all fun chip => chip.isMutable || chip.noMemoize)

#guard fibCircuitCompileCheck == .ok true

/-- Write the Goldilocks v3 `.ixa` package and JSON fixture for `fbipListFir` to disk
(for direct consumption by `crates/aiur`'s `MutableStarkBackend`). -/
def writeFbipFixture (ixaPath jsonPath : System.FilePath) : IO Unit := do
  let ixa ← IO.ofExcept fbipListIxaBytes
  let json ← IO.ofExcept fbipListJson
  if let some dir := ixaPath.parent then IO.FS.createDirAll dir
  if let some dir := jsonPath.parent then IO.FS.createDirAll dir
  IO.FS.writeBinFile ixaPath ixa
  IO.FS.writeFile jsonPath json

/-! ## Certified Structural Properties -/

/-- Every program accepted by `compileFirToMutable` uses the append-only push log for every
function (`isMutable = true ∨ noMemoize = true`, zero memoized hashmap queries). -/
theorem compileFirToMutable_default_allPushLog {F : Program}
    {P : IxCC.Own.Plain.Program} {prog : MutProgram Nat}
    (h : compileFirToMutable F = .ok (P, prog)) :
    ∀ func ∈ prog.functions, func.isMutable = true ∨ func.noMemoize = true :=
  lowerOwnPlain_default_allPushLog (compileFirToMutable_checked h).2

/-- Every program accepted by `compileFirToMutable` contains zero immutable `.store`/`.load`
operations (100% mutable RAM heap pointers). -/
theorem compileFirToMutable_default_noImmutablePtrs {F : Program}
    {P : IxCC.Own.Plain.Program} {prog : MutProgram Nat}
    (h : compileFirToMutable F = .ok (P, prog)) :
    ∀ func ∈ prog.functions, noImmutablePtrs func.body = true :=
  lowerOwnPlain_default_noImmutablePtrs (compileFirToMutable_checked h).2

/-- Every program accepted by `compileFirToMutable` emits valid `repEnums` declarations. -/
theorem compileFirToMutable_default_enums_valid {F : Program}
    {P : IxCC.Own.Plain.Program} {prog : MutProgram Nat}
    (h : compileFirToMutable F = .ok (P, prog)) :
    checkMutDeclarations prog.enums = .ok () :=
  lowerOwnPlain_enums_valid (compileFirToMutable_checked h).2

/-- Every typechecked Goldilocks instantiation of a `compileFirToMutable` output satisfies
`PrimSpec.HasPrims`. -/
theorem compileFirToMutable_default_hasPrims {F : Program}
    {P : IxCC.Own.Plain.Program} {prog : MutProgram Nat}
    (h : compileFirToMutable F = .ok (P, prog))
    (htc : Aiur.Mutable.typecheck (prog.toField PrimSpec.GF) = .ok ()) :
    PrimSpec.HasPrims (prog.toField PrimSpec.GF) :=
  lowerOwnPlain_hasPrims (compileFirToMutable_checked h).2 htc

/-- Every program accepted by `compileFirToMutable` and compiled to Goldilocks bytecode
preserves fail-closed Perceus ownership (`checkOwnedAuto = true`), zero memoization across all
source and bytecode functions, zero immutable pointers, and v3 bytecode format. -/
theorem compileFirToMutable_bytecode_invariants {F : Program}
    {P : IxCC.Own.Plain.Program} {prog : MutProgram Nat}
    {entries : List String} {bc : MutBytecode PrimSpec.GF}
    (hcomp : compileFirToMutable F = .ok (P, prog))
    (hbc : Aiur.Mutable.compileBytecode (prog.toField PrimSpec.GF) entries = .ok bc) :
    IxCC.Own.Plain.checkOwnedAuto F P.bodies P.borrows P.uniqs = true ∧
    (∀ func ∈ prog.functions, func.isMutable = true ∨ func.noMemoize = true) ∧
    (∀ func ∈ prog.functions, noImmutablePtrs func.body = true) ∧
    (∀ func ∈ bc.functions, func.isMutable = true ∨ func.noMemoize = true) ∧
    Aiur.Mutable.mutBytecodeVersion bc = 3 := by
  obtain ⟨hown, hlow⟩ := compileFirToMutable_checked hcomp
  have hpush := lowerOwnPlain_default_allPushLog hlow
  have hnoimm := lowerOwnPlain_default_noImmutablePtrs hlow
  have hflags := (Aiur.Mutable.compileBytecode_preserves_flags hbc).1
  have hbcPush : ∀ func ∈ bc.functions, func.isMutable = true ∨ func.noMemoize = true := by
    intro func hmem
    have hpair : (func.name, func.isMutable, func.noMemoize) ∈
        bc.functions.map (fun g => (g.name, g.isMutable, g.noMemoize)) :=
      List.mem_map.mpr ⟨func, hmem, rfl⟩
    rw [hflags] at hpair
    simp only [MutProgram.toField, MutProgram.map, List.map_map, Function.comp_def,
      MutFunction.map, List.mem_map] at hpair
    obtain ⟨srcFunc, hsrcMem, hsrcEq⟩ := hpair
    simp only [Prod.mk.injEq] at hsrcEq
    obtain ⟨_, hmut, hnomemo⟩ := hsrcEq
    rw [← hmut, ← hnomemo]
    exact hpush srcFunc hsrcMem
  have hrtMem : fn_free_push ∈ prog.functions :=
    lowerOwnPlain_runtime_mem hlow fn_free_push (by simp [runtimeFunctions])
  have hhasPush : bc.hasPushLogFunctions = true := by
    rw [Aiur.Mutable.compileBytecode_hasPushLogFunctions hbc]
    rw [List.any_eq_true]
    refine ⟨fn_free_push.map (Nat.cast : Nat → PrimSpec.GF), ?_, ?_⟩
    · exact List.mem_map.mpr ⟨fn_free_push, hrtMem, rfl⟩
    · simp [MutFunction.map, fn_free_push]
  have hver : Aiur.Mutable.mutBytecodeVersion bc = 3 :=
    (Aiur.Mutable.mutBytecodeVersion_eq_three_iff bc).mpr hhasPush
  exact ⟨hown, hpush, hnoimm, hbcPush, hver⟩

/-- Benchmark 1 (`fbipListFir`) structural & export certificate. -/
theorem fbipListFir_invariants
    {P : IxCC.Own.Plain.Program} {prog : MutProgram Nat}
    {bc : MutBytecode PrimSpec.GF}
    (hcomp : compileFirToMutable fbipListFir = .ok (P, prog))
    (hbc : Aiur.Mutable.compileBytecode (prog.toField PrimSpec.GF) [entryName 0, entryName 1] =
      .ok bc) :
    IxCC.Own.Plain.checkOwnedAuto fbipListFir P.bodies P.borrows P.uniqs = true ∧
    (∀ func ∈ prog.functions, func.isMutable = true ∨ func.noMemoize = true) ∧
    (∀ func ∈ prog.functions, noImmutablePtrs func.body = true) ∧
    (∀ func ∈ bc.functions, func.isMutable = true ∨ func.noMemoize = true) ∧
    Aiur.Mutable.mutBytecodeVersion bc = 3 :=
  compileFirToMutable_bytecode_invariants hcomp hbc

/-- Benchmark 2 (`sharedReuseFir`) structural certificate. -/
theorem sharedReuseFir_invariants
    {P : IxCC.Own.Plain.Program} {prog : MutProgram Nat}
    (hcomp : compileFirToMutable sharedReuseFir = .ok (P, prog)) :
    IxCC.Own.Plain.checkOwnedAuto sharedReuseFir P.bodies P.borrows P.uniqs = true ∧
    (∀ func ∈ prog.functions, func.isMutable = true ∨ func.noMemoize = true) ∧
    (∀ func ∈ prog.functions, noImmutablePtrs func.body = true) ∧
    checkMutDeclarations prog.enums = .ok () :=
  ⟨(compileFirToMutable_checked hcomp).1,
   compileFirToMutable_default_allPushLog hcomp,
   compileFirToMutable_default_noImmutablePtrs hcomp,
   compileFirToMutable_default_enums_valid hcomp⟩

/-- Benchmark 3 (`fibFir`) structural certificate. -/
theorem fibFir_invariants
    {P : IxCC.Own.Plain.Program} {prog : MutProgram Nat}
    (hcomp : compileFirToMutable fibFir = .ok (P, prog)) :
    IxCC.Own.Plain.checkOwnedAuto fibFir P.bodies P.borrows P.uniqs = true ∧
    (∀ func ∈ prog.functions, func.isMutable = true ∨ func.noMemoize = true) ∧
    (∀ func ∈ prog.functions, noImmutablePtrs func.body = true) ∧
    checkMutDeclarations prog.enums = .ok () :=
  ⟨(compileFirToMutable_checked hcomp).1,
   compileFirToMutable_default_allPushLog hcomp,
   compileFirToMutable_default_noImmutablePtrs hcomp,
   compileFirToMutable_default_enums_valid hcomp⟩

end IxCCAiur.Mutable.Examples
