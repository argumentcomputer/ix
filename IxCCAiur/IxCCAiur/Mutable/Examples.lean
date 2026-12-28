import IxCCAiur.Mutable.Lower
import IxCC.Fir.Semantics
import Aiur.Mutable.Export
import Aiur.Mutable.Circuit.Compile

set_option autoImplicit false
set_option backward.do.legacy false

/-! # End-to-End Typed Unboxed 4-Class Full-RC + Leaking Perceus/FBIP Benchmarks for Mutable Aiur (`IxCCAiur.Mutable.Examples`)

Concrete `IxCC.Fir.Program` benchmarks compiled end-to-end through `compileFirToMutable`
(certified STARK-friendly FIR optimizer `starkFirOpt` + fail-closed Perceus ownership via
`IxCC.Own.Plain.checkOwnedAuto` + zero-TCB polyvariant `ShapeInfer` + typed unboxed 4-class
Full-RC leaking `lowerOwnPlain` with dedicated 4-col `ArrCell` / 2-col `ArrVal`, 1-constructor
irrefutable `CellS/M/L` cells, zero free lists / zero `fl` threading, inline `.alloc`,
non-recursive join-point elimination/inlining, `PrimSpec`'s 8-bit shared `u8_pair_in` 64-bit
`Nat` / Stage-W1 `WordOp` pure primitives, `Runtime`'s typed `ArrVal`/`ArrCell` `Array`
helpers, and `demotePureMutFns` under global `MutProgram.noMemoize = true`):

1. **Global zero-memoization & zero immutable pointers:** every lowered program sets global
   `prog.noMemoize = true` (preserved through `compileBytecode` as `bc.noMemoize = true` with
   `bc.hasSliceOpsOrTypes = true` / v3 format via `ArrCell::Live(Field, Field, &mut [Val])`, and
   through `Aiur.Mutable.Circuit.compile` as `sys.noMemoize = true`) and contains zero
   `.store`/`.load` instructions (`noImmutablePtrs func.body = true`).
2. **Certified fast table-sharing verification (`typecheckWithoutTables`):** because
   `PrimSpec.primTables` contains the 65,536-row shared `u8_pair_in` table, executable checks
   and export helpers (`compileAndCheckGF`, `runCompiledEntry`, `compileToBytecodeFast`,
   `compileCircuitFast`) validate functions and declarations via `typecheckWithoutTables` and
   bridge to full `Aiur.Mutable.typecheck`, `Aiur.Mutable.compileBytecode`, and
   `Aiur.Mutable.Circuit.compile` via `typecheck_toField_of_withoutTables` and
   `PrimSpec.primTables_check_toField`.
3. **4-class Full-RC RAM cell & value widths:** `Val` has width 3, unboxed `ArrVal` has width 2,
   1-constructor `ArrCell` has width 4, 1-constructor `CellS` (arity 1..2, 0 tag columns) has
   width 9, `CellM` (arity 3..5) has width 18, and `CellL` has width 1 when no arity-`≥ 6`
   constructors exist (21 for arity 6).
4. **Benchmark 1 — FBIP in-place list pipeline (`fbipListFir`):**
   - `main0(n)`: `sumList (revList (mapInc (mkList n)))` — Perceus `.reset`/`.reuse` fires in
     both `mapInc` and `revGo`, keeping `ram.length = n` (`n` small `CellS` nodes of width 9
     vs `3*n` without FBIP; 0 new allocations in `mapInc` and `revList`, no root `fl` cell).
   - `main1(n)`: builds list A (`n` cells), maps `+1` in-place (0 new allocs), sums & leaks A,
     rebuilds list B (`n` fresh cells), reverses B in-place (0 new allocs), sums & leaks B —
     4 logical list constructions in `2*n` physical `CellS` cells (`ram.length = 2*n`).
5. **Benchmark 2 — Shared vs unique dynamic reuse (`sharedReuseFir`):**
   shares `xs` (`rc = 2`), maps once (dynamic `rc > 1` fallback allocates `n` fresh `CellS`
   cells while decrementing `xs` back to `rc = 1`), maps a second time (dynamic `rc == 1`
   reuses `xs` in-place), sums & leaks both lists, then rebuilds `ws` (`n` fresh cells) —
   4 lists in `3*n` physical `CellS` cells (`ram.length = 3*n`).
6. **Benchmark 3 — Pure numeric recursion (`fibFir`):**
   exercises `PrimSpec`'s 64-bit `Nat` helpers (`p_ble`, `p_sub`, `p_add`, 8-bit pair range
   tables) under global `noMemoize = true` with 0 heap allocations (`ram.length = 0`).
7. **Benchmark 4 — `MutSlice<Val>` Dynamic `Array` + 64-Bit `WordOp` FBIP (`fbipArrayFir`):**
   - `main0(n)`: builds an `Array` of `n` entries via `arrEmpty` + loop of `arrPush` (O(1)
     in-place + 2× geometric growth across `cap = 4 → 8`), updates every slot in-place via
     `arrSet` using 64-bit `UInt64` hash mixing (`word .w64 .mul`, `word .w64 .xor`,
     `word .w64 .shiftRight`, `word .w64 .land` with 63-bit constant `0x2545f4914f6cdd1d`),
     reads slots via O(1) `arrGet` + `arrSize`, pops in-place via `arrPop`, and returns the
     63-bit checksum (`< 2^63`) with 0 extra RAM allocations (`ram.length = 0` for `n = 0`,
     `5` for `n = 1..4`, `13` for `n = 5..8`).
   - `main1(n)`: shared vs unique array `arrSet` (`rc = 2` CoW fallback once costing `n + 1`
     RAM cells followed by `rc = 1` in-place `arrSet` costing 0 RAM cells: `ram.length = 0`
     for `n = 0`, `8` for `n = 2`).
8. **Benchmark 5 — 3-Size-Class + Dead `Nat.pow 2 64` DCE + Non-Recursive JP Inlining
   (`sizeClassDceJpFir`):**
   exercises all three size-class buckets (`.small` `CellS` width 9, `.medium` `CellM`
   width 18, `.large` `CellL` width 21), verifies `starkFirOpt` deforests all 3 temporary
   cells and eliminates the dead `let _ := Nat.pow 2 64` chain (`ram.length = 0` across both
   calls), exercises inline `natBeq` + fast `p_xor32`, and eliminates/inlines all 3
   non-recursive join points (0 lifted JP functions emitted).
9. **Rust-compatible Goldilocks v3 `.ixa` + JSON export** (`fbipListBytecode`,
   `fbipListIxaBytes`, `fbipListJson`, `writeFbipFixture`, `fbipArrayBytecode`,
   `fbipArrayIxaBytes`, `fbipArrayJson`, `writeArrayFixture`) and certified
   `compileCircuitFast` / `Aiur.Mutable.Circuit.compile`.
-/

namespace IxCCAiur.Mutable.Examples

open Aiur.Mutable
open IxCC.Fir
open IxCC.Key (CtorKey)

/-! ## Shared Constructor Table (`Nat`, `Bool`, `List`, plus `.medium`/`.large` Benchmark Ctors) -/

def kNatZero : CtorKey := .src 0
def kNatSucc : CtorKey := .src 1
def kBoolFalse : CtorKey := .src 2
def kBoolTrue : CtorKey := .src 3
def kListNil : CtorKey := .src 4
def kListCons : CtorKey := .src 5
def kQuad : CtorKey := .src 6
def kHex : CtorKey := .src 7

def sharedCtors : List IxCC.Lam.CtorInfo := [
  { key := kNatZero, tag := 0, arity := 0 },
  { key := kNatSucc, tag := 1, arity := 1 },
  { key := kBoolFalse, tag := 0, arity := 0 },
  { key := kBoolTrue, tag := 1, arity := 0 },
  { key := kListNil, tag := 0, arity := 0 },
  { key := kListCons, tag := 1, arity := 2 }
]

def sizeClassCtors : List IxCC.Lam.CtorInfo :=
  sharedCtors ++ [
    { key := kQuad, tag := 0, arity := 4 },
    { key := kHex, tag := 0, arity := 6 }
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

def cQuad : CtorInfo :=
  { key := kQuad, tag := 0, nobj := 4, fieldKinds := List.replicate 4 .shared }

def cHex : CtorInfo :=
  { key := kHex, tag := 0, nobj := 6, fieldKinds := List.replicate 6 .shared }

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

/-- `f6(n)`: build list A = `mkList n`, map `+1` in-place, sum & leak A, rebuild list B = `mkList n`,
reverse B in-place, sum & leak B, and return `sumA + sumB`. -/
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
1. `xs = mkList n` (`n` fresh `CellS` cells)
2. `ys = mapInc xs` (`xs` shared with `rc = 2` → dynamic fallback allocates `n` fresh cells and
   decrements `xs` back to `rc = 1`)
3. `zs = mapInc xs` (`xs` now unique with `rc = 1` → dynamic reuse overwrites `xs` in-place!)
4. `sumList ys`, `sumList zs` (leaks both lists after summing)
5. `ws = mkList n` (`n` fresh `CellS` cells)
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

/-! ## Benchmark 4 — `MutSlice<Val>` Dynamic `Array` + 64-Bit `WordOp` FBIP (`fbipArrayFir`) -/

/-- Real 63-bit xorshift64* mixing multiplier (`< 2^63`, both 32-bit limbs non-zero). -/
def hashMixConst64 : Nat := 0x2545f4914f6cdd1d

/-- 63-bit mask (`2^63 - 1`) keeping public Goldilocks `Field` checksums strictly below `2^63`. -/
def mask63 : Nat := 0x7fffffffffffffff

/-- `f0(x, salt)`: 64-bit `UInt64` hash mixer exercising `word .w64 .xor`, `word .w64 .mul`
with `hashMixConst64` (`0x2545f4914f6cdd1d`), `word .w64 .shiftRight`, and `word .w64 .land`. -/
def fnHashMix64 : Fun :=
  { key := .const 0 []
    params := [(0, .tobj), (1, .tobj)]
    vars := 7
    joins := 0
    body :=
      .bind 2 (.prim (.word .w64 .xor) [.var 0, .var 1]) <|
      .bind 3 (.prim (.word .w64 .mul) [.var 2, .lit (.nat hashMixConst64)]) <|
      .bind 4 (.prim (.word .w64 .shiftRight) [.var 3, .lit (.nat 13)]) <|
      .bind 5 (.prim (.word .w64 .xor) [.var 3, .var 4]) <|
      .bind 6 (.prim (.word .w64 .land) [.var 5, .lit (.nat mask63)]) <|
      .ret (.var 6) }

/-- `f1(n)`: builds `#[1, 2, ..., n]` via `arrEmpty` + loop of `arrPush` (O(1) in-place with
2× geometric capacity growth across `4 → 8 → ...`). -/
def fnBuildArr : Fun :=
  { key := .const 1 []
    params := [(0, .tobj)]
    vars := 7
    joins := 1
    body :=
      .bind 1 (.prim (.arr .empty) [.lit (.nat 0)]) <|
      .jp 0 [2, 3] true
        (.bind 4 (.prim .natBlt [.var 2, .var 0]) <|
          .case 4 [
            .mk kBoolFalse (.ret (.var 3)),
            .mk kBoolTrue
              (.bind 5 (.prim .natAdd [.var 2, .lit (.nat 1)]) <|
               .bind 6 (.prim (.arr .push) [.var 3, .var 5]) <|
               .jmp 0 [.var 5, .var 6])
          ] none)
        (.jmp 0 [.lit (.nat 0), .var 1]) }

/-- `f2(a, salt, i, n)`: tail-recursively updates slots `i .. n - 1` of owned array `a` via
`arrSet` using `fnHashMix64`. Because `arrSet` consumes parameter `0` directly, `liveMapArr`
infers `a` as owned (`borrows = false`): O(1) in-place writes when `rc == 1`, and a single
CoW clone on `i = 0` followed by `n - 1` in-place writes when `rc > 1`. -/
def fnMixArr : Fun :=
  { key := .const 2 []
    params := [(0, .tobj), (1, .tobj), (2, .tobj), (3, .tobj)]
    vars := 10
    joins := 0
    body :=
      .bind 4 (.prim .natBlt [.var 2, .var 3]) <|
      .case 4 [
        .mk kBoolFalse (.ret (.var 0)),
        .mk kBoolTrue
          (.bind 5 (.prim (.arr .get) [.var 0, .var 2]) <|
           .bind 6 (.prim .natAdd [.var 1, .var 2]) <|
           .bind 7 (.call 0 [.var 5, .var 6]) <|
           .bind 8 (.prim (.arr .set) [.var 0, .var 2, .var 7]) <|
           .bind 9 (.prim .natAdd [.var 2, .lit (.nat 1)]) <|
           .tcall 2 [.var 8, .var 1, .var 9, .var 3])
      ] none }

/-- `f3(a)`: reads `sz = arrSize(a)` and XOR-accumulates every slot via O(1) `arrGet`, mixed
with `sz` and masked to 63 bits (`< 2^63`). -/
def fnChecksumArr : Fun :=
  { key := .const 3 []
    params := [(0, .tobj)]
    vars := 10
    joins := 1
    body :=
      .bind 1 (.prim (.arr .size) [.var 0]) <|
      .jp 0 [2, 3] true
        (.bind 4 (.prim .natBlt [.var 2, .var 1]) <|
          .case 4 [
            .mk kBoolFalse
              (.bind 8 (.prim (.word .w64 .xor) [.var 3, .var 1]) <|
               .bind 9 (.prim (.word .w64 .land) [.var 8, .lit (.nat mask63)]) <|
               .ret (.var 9)),
            .mk kBoolTrue
              (.bind 5 (.prim (.arr .get) [.var 0, .var 2]) <|
               .bind 6 (.prim (.word .w64 .xor) [.var 3, .var 5]) <|
               .bind 7 (.prim .natAdd [.var 2, .lit (.nat 1)]) <|
               .jmp 0 [.var 7, .var 6])
          ] none)
        (.jmp 0 [.lit (.nat 0), .lit (.nat 0)]) }

/-- `f4(n)` (`main0`): builds an `Array` of `n` entries via `arrEmpty` + `arrPush` loop (2×
growth), mixes every slot in-place via `arrSet` + 64-bit `UInt64` hash mixing (`rc == 1`,
0 extra allocations), computes `chkFull` via `arrSize` + `arrGet`, pops the last element
in-place via `arrPop` (`rc == 1`, 0 extra allocations), computes `chkPop`, and returns
`(chkFull ^^^ chkPop) &&& mask63 < 2^63`. -/
def fnArrayMain0 : Fun :=
  { key := .const 4 []
    params := [(0, .tobj)]
    vars := 9
    joins := 0
    body :=
      .bind 1 (.call 1 [.var 0]) <|
      .bind 2 (.prim (.arr .size) [.var 1]) <|
      .bind 3 (.call 2 [.var 1, .lit (.nat 0x123456789abcdef), .lit (.nat 0), .var 2]) <|
      .bind 4 (.call 3 [.var 3]) <|
      .bind 5 (.prim (.arr .pop) [.var 3]) <|
      .bind 6 (.call 3 [.var 5]) <|
      .bind 7 (.prim (.word .w64 .xor) [.var 4, .var 6]) <|
      .bind 8 (.prim (.word .w64 .land) [.var 7, .lit (.nat mask63)]) <|
      .ret (.var 8) }

/-- `f5(n)` (`main1`): builds `a = buildArr n`, then exercises shared vs unique `arrSet`:
1. `b = mixArr a salt1 0 n` (`a` shared with `rc = 2` → CoW fallback clones `a` once on slot 0
   costing `n + 1` RAM cells and decrements `a` back to `rc = 1`, then updates slots `1..n-1`
   of `b` in-place);
2. `c = mixArr a salt2 0 n` (`a` now unique with `rc = 1` → updates all `n` slots of `a`
   in-place with 0 allocations);
3. returns `(checksum b ^^^ checksum c) &&& mask63 < 2^63`. -/
def fnArrayMain1 : Fun :=
  { key := .const 5 []
    params := [(0, .tobj)]
    vars := 9
    joins := 0
    body :=
      .bind 1 (.call 1 [.var 0]) <|
      .bind 2 (.prim (.arr .size) [.var 1]) <|
      .bind 3 (.call 2 [.var 1, .lit (.nat 0x1111111111111111), .lit (.nat 0), .var 2]) <|
      .bind 4 (.call 2 [.var 1, .lit (.nat 0x2222222222222222), .lit (.nat 0), .var 2]) <|
      .bind 5 (.call 3 [.var 3]) <|
      .bind 6 (.call 3 [.var 4]) <|
      .bind 7 (.prim (.word .w64 .xor) [.var 5, .var 6]) <|
      .bind 8 (.prim (.word .w64 .land) [.var 7, .lit (.nat mask63)]) <|
      .ret (.var 8) }

def fbipArrayFir : Program :=
  { funs := IxCC.Src.NatMap.ofList
      [ (0, fnHashMix64)
      , (1, fnBuildArr)
      , (2, fnMixArr)
      , (3, fnChecksumArr)
      , (4, fnArrayMain0)
      , (5, fnArrayMain1) ]
    size := 6
    exports := [4, 5]
    ctors := sharedCtors
    known := sharedKnown }

/-! ## Benchmark 5 — 3-Size-Class Recycling + Dead `Nat.pow 2 64` DCE + JP-Inlining (`sizeClassDceJpFir`) -/

/-- `f0(x)`:
- Contains a dead `let a := 2; let b := 64; let _ := Nat.pow a b` chain (modeling `UInt64.size`
  erasure) eliminated by certified `dcePurePrimFir` before lowering (preventing a `p_pow` trap).
- Declares three non-recursive join points: `jp 0` (dead → dropped), `jp 1` (tiny 2-use leaf →
  inlined), and `jp 2` (1-use body → inlined), emitting ZERO lifted `j0_*` functions.
- Allocates, projects, and drops across all 3 size classes (`.small` `Cons`, `.medium` `Quad`,
  `.large` `Hex`), plus inline `natBeq` (0 hints) and fast 32-bit `word .w32 .xor` (`p_xor32`). -/
def fnSizeClassStep : Fun :=
  { key := .const 0 []
    params := [(0, .tobj)]
    vars := 21
    joins := 3
    body :=
      .bind 1 (.arg (.lit (.nat 2))) <|
      .bind 2 (.arg (.lit (.nat 64))) <|
      .bind 3 (.prim .natPow [.var 1, .var 2]) <|
      .jp 0 [4] false (.ret (.var 4)) <|
      .jp 1 [5] false (.bind 6 (.prim .natAdd [.var 5, .var 0]) (.ret (.var 6))) <|
      .jp 2 [7] false
        (.bind 8 (.ctor cCons [.var 7, .lit (.nat 1)]) <|
         .bind 9 (.proj 8 kListCons 0) <|
         .bind 10 (.ctor cQuad [.var 9, .lit (.nat 2), .lit (.nat 3), .lit (.nat 4)]) <|
         .bind 11 (.proj 10 kQuad 0) <|
         .bind 12 (.proj 10 kQuad 3) <|
         .bind 13 (.ctor cHex [.var 11, .var 12, .lit (.nat 5), .lit (.nat 6), .lit (.nat 7), .lit (.nat 8)]) <|
         .bind 14 (.proj 13 kHex 0) <|
         .bind 15 (.proj 13 kHex 5) <|
         .bind 16 (.prim (.word .w32 .xor) [.var 14, .var 15]) <|
         .bind 17 (.prim .natAdd [.var 16, .var 12]) <|
         .jmp 1 [.var 17]) <|
      .bind 18 (.prim .natBeq [.var 0, .lit (.nat 0)]) <|
      .case 18 [
        .mk kBoolTrue (.jmp 1 [.lit (.nat 100)]),
        .mk kBoolFalse (.jmp 2 [.var 0])
      ] none }

/-- `f1(x)` (`main0`): calls `f0(x)` and `f0(x + 1)` sequentially (`starkFirOpt` deforests all
3 temporary cells across both calls, leaving `ram.length = 0`). -/
def fnSizeClassMain : Fun :=
  { key := .const 1 []
    params := [(0, .tobj)]
    vars := 5
    joins := 0
    body :=
      .bind 1 (.call 0 [.var 0]) <|
      .bind 2 (.prim .natAdd [.var 0, .lit (.nat 1)]) <|
      .bind 3 (.call 0 [.var 2]) <|
      .bind 4 (.prim .natAdd [.var 1, .var 3]) <|
      .ret (.var 4) }

def sizeClassDceJpFir : Program :=
  { funs := IxCC.Src.NatMap.ofList
      [ (0, fnSizeClassStep)
      , (1, fnSizeClassMain) ]
    size := 2
    exports := [1]
    ctors := sizeClassCtors
    known := sharedKnown }

/-! ## Certified Table/Map Preservation & Fast Compilation / Evaluation Helpers -/

/-- Lowering preserves the exact supplied `primTables` and `primMaps`. -/
theorem lowerOwnPlain_tables_maps {P : IxCC.Own.Plain.Program}
    {primFns : List (MutFunction Nat)} {primTables : List (MutTable Nat)}
    {primMaps : List MutMapDecl} {prog : MutProgram Nat}
    (h : lowerOwnPlain P primFns primTables primMaps = .ok prog) :
    prog.tables = primTables ∧ prog.maps = primMaps := by
  unfold lowerOwnPlain lowerOwnPlainWithCert at h
  by_cases hdist : allDistinct (P.source.ctors.map (·.key)) = true
  · simp only [hdist, ↓reduceIte, bind, Except.bind, pure, Except.pure] at h
    by_cases hnoArr : P.source.ctors.all (·.key != .arr) = true
    · simp only [hnoArr, ↓reduceIte] at h
      by_cases hlt : P.source.ctors.length < rcLimit
      · simp only [hlt, ↓reduceIte] at h
        obtain ⟨_, _, h⟩ := Aiur.except_bind_ok.mp h
        obtain ⟨_, _, h⟩ := Aiur.except_bind_ok.mp h
        obtain rfl := Aiur.except_pure_ok.mp h
        exact ⟨rfl, rfl⟩
      · simp [hlt, throw, throwThe, MonadExceptOf.throw] at h
    · simp [hnoArr, throw, throwThe, MonadExceptOf.throw] at h
  · simp [hdist, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

/-- Certified bridge: for any default-compiled program, fast `typecheckWithoutTables` over
Goldilocks implies full `Aiur.Mutable.typecheck` (including `PrimSpec.primTables`). -/
theorem compileFirToMutable_typecheck_of_withoutTables {F : Program}
    {P : IxCC.Own.Plain.Program} {prog : MutProgram Nat}
    (hcomp : compileFirToMutable F = .ok (P, prog))
    (htc : typecheckWithoutTables (prog.toField PrimSpec.GF) = .ok ()) :
    Aiur.Mutable.typecheck (prog.toField PrimSpec.GF) = .ok () := by
  have htm := lowerOwnPlain_tables_maps (compileFirToMutable_checked hcomp).2.2
  exact typecheck_toField_of_withoutTables PrimSpec.goldilocks_smallCast htm.1 htm.2 htc

/-- Certified O(1) Goldilocks field-to-`Nat` decoder for Mutable Aiur slice evaluation. -/
def gfNatDec : Aiur.Mutable.MutNatDecoder PrimSpec.GF where
  toNat x := some (ZMod.val x)
  sound x n h := by
    simp only [Option.some.injEq] at h
    subst h
    exact (ZMod.natCast_zmod_val x).symm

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

/-- Compile `F`, instantiate over Goldilocks once, verify `typecheckWithoutTables` (certified
equivalent to full `Aiur.Mutable.typecheck` via `compileFirToMutable_typecheck_of_withoutTables`)
and `checkEntry` for every export, returning `(P, prog, fp)`. -/
def compileAndCheckGFWithField (F : Program) :
    Except String (IxCC.Own.Plain.Program × MutProgram Nat × MutProgram PrimSpec.GF) := do
  let (P, prog) ← compileFirToMutable F
  let fp := prog.toField PrimSpec.GF
  match typecheckWithoutTables fp with
  | .error e => throw s!"GF typecheck failed: {e}"
  | .ok () => pure ()
  for i in List.range F.exports.length do
    match Aiur.Mutable.checkEntry fp (entryName i) with
    | .error e => throw s!"checkEntry {entryName i} failed: {e}"
    | .ok () => pure ()
  return (P, prog, fp)

/-- Compile `F`, verify `typecheckWithoutTables` on `GF` (certified equivalent to full
`Aiur.Mutable.typecheck` via `compileFirToMutable_typecheck_of_withoutTables`) and `checkEntry`
for every export, and return the compiled `(Own.Plain.Program, MutProgram Nat)` pair. -/
def compileAndCheckGF (F : Program) :
    Except String (IxCC.Own.Plain.Program × MutProgram Nat) := do
  let (P, prog, _) ← compileAndCheckGFWithField F
  return (P, prog)

/-- Run entry `entryIdx` on an already-typechecked Goldilocks program `fp` with `hints` and
certified `gfNatDec`, avoiding repeated `toField` table conversions across multi-input suites. -/
def runCheckedEntry (fp : MutProgram PrimSpec.GF)
    (hints : MutHintProvider PrimSpec.GF fp.enums)
    (entryIdx : Nat) (args : List Nat) (fuel : Nat := 20000) :
    Except String RunMetrics := do
  let name := entryName entryIdx
  match Aiur.Mutable.checkEntry fp name with
  | .error e => throw s!"checkEntry {name} failed: {e}"
  | .ok () => pure ()
  let gfArgs : List (MutSourceValue PrimSpec.GF) :=
    args.map fun n => .field (n : PrimSpec.GF)
  let (bindings, body) ← match Aiur.Mutable.prepareCall fp name gfArgs with
    | .error e => throw s!"prepareCall {name} failed: {repr e}"
    | .ok r => pure r
  match Aiur.Mutable.evalExprWith fp hints gfNatDec bindings fuel body ([], []) with
  | .error e => throw s!"eval {name} failed: {repr e}"
  | .ok (.field v, (heap, ram)) =>
    pure { output := ZMod.val v, heapLen := heap.length, ramLen := ram.length }
  | .ok (other, _) => throw s!"unexpected non-field result: {repr other}"

/-- Run entry `entryIdx` of a compiled `MutProgram Nat` over `Goldilocks.F` using
`typecheckWithoutTables` + `PrimSpec.primHints` + certified `gfNatDec`, returning
`(output, heap.length, ram.length)`. -/
def runCompiledEntry (prog : MutProgram Nat) (entryIdx : Nat) (args : List Nat)
    (fuel : Nat := 20000) : Except String RunMetrics := do
  let fp := prog.toField PrimSpec.GF
  match typecheckWithoutTables fp with
  | .error e => throw s!"GF typecheck failed: {e}"
  | .ok () => pure ()
  runCheckedEntry fp (PrimSpec.primHints prog.enums) entryIdx args fuel

/-- Evaluate entry `entryIdx` of a compiled `MutProgram Nat` over `Goldilocks.F` with
`PrimSpec.primHints` and certified `gfNatDec`, returning the output `Nat`. -/
def evalMut (prog : MutProgram Nat) (entryIdx : Nat) (args : List Nat)
    (fuel : Nat := 20000) : Except String Nat :=
  (runCompiledEntry prog entryIdx args fuel).map (·.output)

/-- Reference `IxCC.Fir.evalCall` evaluator for exported entry `entryIdx` on `Nat` inputs. -/
def evalFirNat (F : Program) (entryIdx : Nat) (args : List Nat)
    (fuel : Nat := 20000) : Except String Nat := do
  let some fid := F.exports[entryIdx]?
    | throw s!"missing export {entryIdx}"
  match IxCC.Fir.evalCall F fuel fid (args.map fun n => .lit (.nat n)) with
  | .ok (.lit (.nat v)) => pure v
  | other => throw s!"Fir.evalCall {fid} failed: {repr other}"

/-- Compile `F` to Goldilocks bytecode via `typecheckWithoutTables` + `compileBytecodeChecked`,
avoiding $O(N^2)$ `Nodup` re-verification on `PrimSpec.primTables` while remaining provably
equal to `Aiur.Mutable.compileBytecode` (`compileToBytecodeFast_ok_eq`). -/
def compileToBytecodeFast (F : Program) (entries : List String) :
    Except String (MutBytecode PrimSpec.GF) :=
  match hcomp : compileFirToMutable F with
  | .error e => .error e
  | .ok (_, prog) =>
    let fp := prog.toField PrimSpec.GF
    match htc : typecheckWithoutTables fp with
    | .error e => .error (reprStr e)
    | .ok () =>
      let htm := lowerOwnPlain_tables_maps (compileFirToMutable_checked hcomp).2.2
      Aiur.Mutable.compileBytecodeChecked fp
        (typecheck_toField_of_withoutTables PrimSpec.goldilocks_smallCast htm.1 htm.2 htc)
        entries

/-- Compile an already-typechecked Goldilocks `MutProgram` into a certified `MutSystem`. -/
def compileCircuitChecked (fp : MutProgram PrimSpec.GF) :
    Except Aiur.Mutable.Circuit.MutCompileError (Aiur.Mutable.Circuit.MutSystem PrimSpec.GF) := do
  for declaration in fp.enums do Aiur.Mutable.Circuit.checkMutEnumTags PrimSpec.GF declaration
  let chips ← fp.functions.mapM (Aiur.Mutable.Circuit.Compiler.lowerFunction fp)
  let _ ← Aiur.Mutable.Circuit.checkMutChips [] chips
  return ⟨chips, fp.enums, fp.tables, fp.maps, fp.noMemoize⟩

/-- Compile a Goldilocks-instantiated `MutProgram` into a certified `MutSystem` via
`typecheckWithoutTables`, provably equal to `Aiur.Mutable.Circuit.compile`
(`compileCircuitFast_ok_eq`). -/
def compileCircuitFast (prog : MutProgram Nat) :
    Except Aiur.Mutable.Circuit.MutCompileError (Aiur.Mutable.Circuit.MutSystem PrimSpec.GF) := do
  let fp := prog.toField PrimSpec.GF
  let _ ← (typecheckWithoutTables fp).mapError Aiur.Mutable.Circuit.MutCompileError.invalidProgram
  compileCircuitChecked fp

/-! ## Concrete `#guard` Checks — Size-Class RAM Layout Widths -/

private def sizeClassWidthsCheck : Except String (List Nat × List Nat) := do
  let tys := [valTy, arrValTy, arrCellTy, cellSTy, cellMTy, cellLTy]
  let wShared := tys.mapM fun ty => ((repEnums sharedCtors).layout ty).map (·.width)
  let w3 := tys.mapM fun ty => ((repEnums sizeClassCtors).layout ty).map (·.width)
  match wShared, w3 with
  | .ok a, .ok b => pure (a, b)
  | .error e, _ => throw s!"shared layout error: {repr e}"
  | _, .error e => throw s!"sizeClass layout error: {repr e}"

-- [Val, ArrVal, ArrCell, CellS, CellM, CellL] (4-class 1-ctor irrefutable cells, 0 tag cols):
--   no large ctors (`sharedCtors`): [3, 2, 4, 9, 18, 1]
--   with arity-6 Hex (`sizeClassCtors`): [3, 2, 4, 9, 18, 21]
#guard sizeClassWidthsCheck == .ok ([3, 2, 4, 9, 18, 1], [3, 2, 4, 9, 18, 21])

/-! ## Concrete `#guard` Checks — Benchmark 1 (`fbipListFir`) -/

private def fbipListSuiteCheck :
    Except String (List Bool × (RunMetrics × RunMetrics × RunMetrics × RunMetrics)) := do
  let (P, prog, fp) ← compileAndCheckGFWithField fbipListFir
  let mapIncFbip := match P.bodies.get? 1 with
    | some body => hasResetAndReuse body
    | none => false
  let revGoFbip := match P.bodies.get? 2 with
    | some body => hasResetAndReuse body
    | none => false
  let noMemo := prog.noMemoize
  let noImmPtrs := prog.functions.all fun func => noImmutablePtrs func.body
  let circuitOk ← match compileCircuitChecked fp with
    | .error e => throw s!"fbipListFir compileCircuitChecked failed: {repr e}"
    | .ok sys => pure (sys.chips.length == prog.functions.length && sys.noMemoize)
  let hints := PrimSpec.primHints fp.enums
  let m0_5 ← runCheckedEntry fp hints 0 [5] 20000
  let m0_8 ← runCheckedEntry fp hints 0 [8] 20000
  let m1_5 ← runCheckedEntry fp hints 1 [5] 20000
  let m1_8 ← runCheckedEntry fp hints 1 [8] 20000
  return ([mapIncFbip, revGoFbip, noMemo, noImmPtrs, circuitOk], (m0_5, m0_8, m1_5, m1_8))

-- main0(5): output = 20, heap = 0, ram = 5  (5 CellS nodes reused in-place vs 15 without FBIP)
-- main0(8): output = 44, heap = 0, ram = 8  (8 CellS nodes reused in-place vs 24 without FBIP)
-- main1(5): output = 35, heap = 0, ram = 10 (5 cells for A + 5 fresh cells for B; map & rev in-place)
-- main1(8): output = 80, heap = 0, ram = 16 (8 cells for A + 8 fresh cells for B; map & rev in-place)
#guard fbipListSuiteCheck == .ok (
  [true, true, true, true, true],
  ( { output := 20, heapLen := 0, ramLen := 5 },
    { output := 44, heapLen := 0, ramLen := 8 },
    { output := 35, heapLen := 0, ramLen := 10 },
    { output := 80, heapLen := 0, ramLen := 16 } )
)

/-! ## Concrete `#guard` Checks — Benchmark 2 (`sharedReuseFir`) -/

private def sharedReuseSuiteCheck : Except String (Bool × Bool × RunMetrics) := do
  let (P, prog, fp) ← compileAndCheckGFWithField sharedReuseFir
  let mapIncDynFbip := match P.bodies.get? 1 with
    | some body => hasDynamicResetAndReuse body
    | none => false
  let circuitOk ← match compileCircuitChecked fp with
    | .error e => throw s!"sharedReuseFir compileCircuitChecked failed: {repr e}"
    | .ok sys => pure (sys.chips.length == prog.functions.length && sys.noMemoize)
  let m ← runCheckedEntry fp (PrimSpec.primHints fp.enums) 0 [4] 20000
  return (mapIncDynFbip, circuitOk, m)

-- n = 4: sum ys = 14, sum zs = 14, sum ws = 10 -> total = 38; heap = 0; ram = 12 (xs + ys + ws; zs reuses xs in-place)
#guard sharedReuseSuiteCheck == .ok (true, true, { output := 38, heapLen := 0, ramLen := 12 })

/-! ## Concrete `#guard` Checks — Benchmark 3 (`fibFir`) -/

private def fibSuiteCheck : Except String (List Bool × RunMetrics × RunMetrics) := do
  let (_, prog, fp) ← compileAndCheckGFWithField fibFir
  let f0Demoted := match prog.functions.find? (·.name == "f0") with
    | some f => !f.isMutable
    | none => false
  let main0Demoted := match prog.functions.find? (·.name == "main0") with
    | some f => !f.isMutable
    | none => false
  let circuitOk ← match compileCircuitChecked fp with
    | .error e => throw s!"fibFir compileCircuitChecked failed: {repr e}"
    | .ok sys => pure (sys.chips.length == prog.functions.length && sys.noMemoize)
  let hints := PrimSpec.primHints fp.enums
  let f5 ← runCheckedEntry fp hints 0 [5] 20000
  let f7 ← runCheckedEntry fp hints 0 [7] 20000
  return ([f0Demoted, main0Demoted, circuitOk], f5, f7)

-- fib(5) = 5, fib(7) = 13, heap = 0, ram = 0 (zero RAM allocations; f0 & main0 demoted pure)
#guard fibSuiteCheck == .ok (
  [true, true, true],
  { output := 5, heapLen := 0, ramLen := 0 },
  { output := 13, heapLen := 0, ramLen := 0 }
)

/-! ## Concrete `#guard` Checks — Benchmark 4 (`fbipArrayFir`) -/

private def fbipArraySuiteCheck :
    Except String (List Bool × List (Nat × Nat)) := do
  let (P, prog, fp) ← compileAndCheckGFWithField fbipArrayFir
  let noMemo := prog.noMemoize
  let noImmPtrs := prog.functions.all fun func => noImmutablePtrs func.body
  let hasArrOps := IxCC.Own.Plain.firHasArrPrim fbipArrayFir
  let mixArrOwnsParam0 := (P.borrows.getD 2 []).getD 0 true == false
  let hashMixDemoted := match prog.functions.find? (·.name == "f0") with
    | some f => !f.isMutable
    | none => false
  let mixArrUsesArrVal := match prog.functions.find? (·.name == "f2") with
    | some f => f.params.head?.map Prod.snd == some arrValTy
    | none => false
  let circuitOk ← match compileCircuitChecked fp with
    | .error e => throw s!"fbipArrayFir compileCircuitChecked failed: {repr e}"
    | .ok sys => pure (sys.chips.length == prog.functions.length && sys.noMemoize)
  let hints := PrimSpec.primHints fp.enums
  let mut metrics : List (Nat × Nat) := []
  -- main0(n): n = 0 (Arr0), n = 1 (cap 4 + pop to Arr0), n = 5 (2× cap 4 → 8 growth)
  for n in [0, 1, 5] do
    let m ← runCheckedEntry fp hints 0 [n] 60000
    let fOut ← evalFirNat fbipArrayFir 0 [n] 60000
    if m.output != fOut || m.output >= fieldEntryLimit then
      throw s!"main0({n}) mismatch: mut={m.output}, fir={fOut}"
    metrics := metrics ++ [(m.heapLen, m.ramLen)]
  -- main1(n): n = 0 (Arr0), n = 2 (shared rc=2 CoW clone + unique rc=1 in-place arrSet)
  for n in [0, 2] do
    let m ← runCheckedEntry fp hints 1 [n] 60000
    let fOut ← evalFirNat fbipArrayFir 1 [n] 60000
    if m.output != fOut || m.output >= fieldEntryLimit then
      throw s!"main1({n}) mismatch: mut={m.output}, fir={fOut}"
    metrics := metrics ++ [(m.heapLen, m.ramLen)]
  return ([noMemo, noImmPtrs, hasArrOps, mixArrOwnsParam0, hashMixDemoted, mixArrUsesArrVal,
    circuitOk], metrics)

-- main0(0): ram = 0  (Arr0; zero RAM allocations)
-- main0(1): ram = 5  (1 ArrCell + 4-slot initial slice; 0 allocs in mixArr/pop)
-- main0(5): ram = 13 (1 ArrCell + 4-slot + 8-slot 2× growth; 0 allocs in mixArr/pop)
-- main1(0): ram = 0  (Arr0; zero RAM allocations)
-- main1(2): ram = 8  (5 + 2-slot CoW clone + 1 ArrCell; rc=2 CoW once, rc=1 in-place)
#guard fbipArraySuiteCheck == .ok (
  [true, true, true, true, true, true, true],
  [(0, 0), (0, 5), (0, 13), (0, 0), (0, 8)]
)

/-! ## Concrete `#guard` Checks — Benchmark 5 (`sizeClassDceJpFir`) -/

private def sizeClassDceJpSuiteCheck :
    Except String (List Bool × RunMetrics × RunMetrics) := do
  let (_, prog, fp) ← compileAndCheckGFWithField sizeClassDceJpFir
  let noLiftedJps := !(prog.functions.any fun f =>
    f.name.startsWith "j0_" || f.name.startsWith "j1_")
  let hasLarge6 := largeArities sizeClassDceJpFir.ctors == [6]
  let noImmPtrs := prog.functions.all fun func => noImmutablePtrs func.body
  let allUserDemoted := ["f0", "f1", "main0"].all fun nm =>
    match prog.functions.find? (·.name == nm) with
    | some f => !f.isMutable
    | none => false
  let circuitOk ← match compileCircuitChecked fp with
    | .error e => throw s!"sizeClassDceJpFir compileCircuitChecked failed: {repr e}"
    | .ok sys => pure (sys.chips.length == prog.functions.length && sys.noMemoize)
  let hints := PrimSpec.primHints fp.enums
  let m0 ← runCheckedEntry fp hints 0 [0] 20000
  let m10 ← runCheckedEntry fp hints 0 [10] 20000
  let f0 ← evalFirNat sizeClassDceJpFir 0 [0] 20000
  let f10 ← evalFirNat sizeClassDceJpFir 0 [10] 20000
  if m0.output != f0 || m10.output != f10 then
    throw s!"sizeClassDceJp mismatch: mut=({m0.output}, {m10.output}), fir=({f0}, {f10})"
  return ([noLiftedJps, hasLarge6, noImmPtrs, allUserDemoted, circuitOk], m0, m10)

-- main0(0)  = 114, heap = 0, ram = 0 (starkFirOpt deforests all 3 temp cells; all user fns demoted pure)
-- main0(10) = 34,  heap = 0, ram = 0 (zero RAM allocations across both calls)
#guard sizeClassDceJpSuiteCheck == .ok (
  [true, true, true, true, true],
  { output := 114, heapLen := 0, ramLen := 0 },
  { output := 34, heapLen := 0, ramLen := 0 }
)

/-! ## Bytecode, `.ixa`, JSON Export & Fixture Writers -/

def fbipListBytecode : Except String (MutBytecode PrimSpec.GF) :=
  compileToBytecodeFast fbipListFir [entryName 0, entryName 1]

def fbipListIxaBytes : Except String ByteArray := do
  let bc ← fbipListBytecode
  Aiur.Mutable.encodeProgramBytes bc Aiur.Library.U32.Goldilocks.modulus ZMod.val

def fbipListJson : Except String String := do
  let bc ← fbipListBytecode
  Aiur.Mutable.toJsonString bc Aiur.Library.U32.Goldilocks.modulus ZMod.val

def fbipArrayBytecode : Except String (MutBytecode PrimSpec.GF) :=
  compileToBytecodeFast fbipArrayFir [entryName 0, entryName 1]

def fbipArrayIxaBytes : Except String ByteArray := do
  let bc ← fbipArrayBytecode
  Aiur.Mutable.encodeProgramBytes bc Aiur.Library.U32.Goldilocks.modulus ZMod.val

def fbipArrayJson : Except String String := do
  let bc ← fbipArrayBytecode
  Aiur.Mutable.toJsonString bc Aiur.Library.U32.Goldilocks.modulus ZMod.val

def sizeClassDceJpBytecode : Except String (MutBytecode PrimSpec.GF) :=
  compileToBytecodeFast sizeClassDceJpFir [entryName 0]

private def fbipExportCheck : Except String Bool := do
  let bc ← fbipListBytecode
  let ixa ← Aiur.Mutable.encodeProgramBytes bc Aiur.Library.U32.Goldilocks.modulus ZMod.val
  let magicOk := ixa.size > 8 && ixa.extract 0 8 == Aiur.Artifact.packageMagic
  let versionOk := Aiur.Mutable.mutBytecodeVersion bc == 3
  let noMemoOk := bc.noMemoize
  let sliceOk := bc.hasSliceOpsOrTypes
  let entriesOk := bc.entries.map Prod.fst == [entryName 0, entryName 1]
  return magicOk && versionOk && noMemoOk && sliceOk && entriesOk

#guard fbipExportCheck == .ok true

private def fbipArrayExportCheck : Except String Bool := do
  let bc ← fbipArrayBytecode
  let ixa ← Aiur.Mutable.encodeProgramBytes bc Aiur.Library.U32.Goldilocks.modulus ZMod.val
  let magicOk := ixa.size > 8 && ixa.extract 0 8 == Aiur.Artifact.packageMagic
  let versionOk := Aiur.Mutable.mutBytecodeVersion bc == 3
  let noMemoOk := bc.noMemoize
  let sliceOk := bc.hasSliceOpsOrTypes
  let entriesOk := bc.entries.map Prod.fst == [entryName 0, entryName 1]
  return magicOk && versionOk && noMemoOk && sliceOk && entriesOk

#guard fbipArrayExportCheck == .ok true

/-- Write the Goldilocks v3 `.ixa` package and JSON fixture for `fbipListFir` to disk
(for direct consumption by `crates/aiur`'s `MutableStarkBackend`). -/
def writeFbipFixture (ixaPath jsonPath : System.FilePath) : IO Unit := do
  let ixa ← IO.ofExcept fbipListIxaBytes
  let json ← IO.ofExcept fbipListJson
  if let some dir := ixaPath.parent then IO.FS.createDirAll dir
  if let some dir := jsonPath.parent then IO.FS.createDirAll dir
  IO.FS.writeBinFile ixaPath ixa
  IO.FS.writeFile jsonPath json

/-- Write the Goldilocks v3 `.ixa` package and JSON fixture for `fbipArrayFir` to disk
(for direct consumption by `crates/aiur`'s `MutableStarkBackend`). -/
def writeArrayFixture (ixaPath jsonPath : System.FilePath) : IO Unit := do
  let ixa ← IO.ofExcept fbipArrayIxaBytes
  let json ← IO.ofExcept fbipArrayJson
  if let some dir := ixaPath.parent then IO.FS.createDirAll dir
  if let some dir := jsonPath.parent then IO.FS.createDirAll dir
  IO.FS.writeBinFile ixaPath ixa
  IO.FS.writeFile jsonPath json

/-! ## Certified Structural Properties -/

/-- `compileToBytecodeFast` is sound and exact with respect to full `Aiur.Mutable.compileBytecode`. -/
theorem compileToBytecodeFast_ok_eq {F : Program} {entries : List String}
    {bc : MutBytecode PrimSpec.GF}
    (h : compileToBytecodeFast F entries = .ok bc) :
    ∃ P prog, compileFirToMutable F = .ok (P, prog) ∧
      Aiur.Mutable.compileBytecode (prog.toField PrimSpec.GF) entries = .ok bc := by
  unfold compileToBytecodeFast at h
  split at h
  · simp at h
  · rename_i P prog hcomp
    dsimp only at h
    split at h
    · simp at h
    · rename_i htc
      have hfull := compileFirToMutable_typecheck_of_withoutTables hcomp htc
      refine ⟨P, prog, hcomp, ?_⟩
      unfold Aiur.Mutable.compileBytecode
      split
      · rename_i e he
        rw [hfull] at he
        cases he
      · exact h

/-- `compileCircuitChecked` agrees with full `Aiur.Mutable.Circuit.compile` whenever `prog`
uses `defaultPrimTables`/`defaultPrimMaps` and passes `typecheckWithoutTables`. -/
theorem compileCircuitChecked_ok_eq {prog : MutProgram Nat}
    (htbls : prog.tables = defaultPrimTables)
    (hmaps : prog.maps = defaultPrimMaps)
    (htc : typecheckWithoutTables (prog.toField PrimSpec.GF) = .ok ())
    {sys : Aiur.Mutable.Circuit.MutSystem PrimSpec.GF}
    (h : compileCircuitChecked (prog.toField PrimSpec.GF) = .ok sys) :
    Aiur.Mutable.Circuit.compile (prog.toField PrimSpec.GF) = .ok sys := by
  unfold Aiur.Mutable.Circuit.compile
  have hfull := typecheck_toField_of_withoutTables PrimSpec.goldilocks_smallCast htbls hmaps htc
  simpa [compileCircuitChecked, hfull, Except.mapError, bind, Except.bind] using h

/-- `compileCircuitFast` is sound and exact with respect to full `Aiur.Mutable.Circuit.compile`
whenever `prog` carries `defaultPrimTables` and `defaultPrimMaps`. -/
theorem compileCircuitFast_ok_eq {prog : MutProgram Nat}
    (htbls : prog.tables = defaultPrimTables)
    (hmaps : prog.maps = defaultPrimMaps)
    {sys : Aiur.Mutable.Circuit.MutSystem PrimSpec.GF}
    (h : compileCircuitFast prog = .ok sys) :
    Aiur.Mutable.Circuit.compile (prog.toField PrimSpec.GF) = .ok sys := by
  unfold compileCircuitFast at h
  obtain ⟨_, htc, hrest⟩ := Aiur.except_bind_ok.mp h
  cases hwt : typecheckWithoutTables (prog.toField PrimSpec.GF) with
  | error e => simp [hwt, Except.mapError] at htc
  | ok u =>
    cases u
    exact compileCircuitChecked_ok_eq htbls hmaps hwt hrest

/-- Every program accepted by `compileFirToMutable` sets global `noMemoize = true`
(zero memoized `QueryMap` hashmaps and zero timestamps on pure primitives). -/
theorem compileFirToMutable_default_noMemoize {F : Program}
    {P : IxCC.Own.Plain.Program} {prog : MutProgram Nat}
    (h : compileFirToMutable F = .ok (P, prog)) :
    prog.noMemoize = true :=
  lowerOwnPlain_noMemoize (compileFirToMutable_checked h).2.2

/-- Every program accepted by `compileFirToMutable` contains zero immutable `.store`/`.load`
operations (100% mutable RAM heap pointers and slices). -/
theorem compileFirToMutable_default_noImmutablePtrs {F : Program}
    {P : IxCC.Own.Plain.Program} {prog : MutProgram Nat}
    (h : compileFirToMutable F = .ok (P, prog)) :
    ∀ func ∈ prog.functions, noImmutablePtrs func.body = true :=
  lowerOwnPlain_default_noImmutablePtrs (compileFirToMutable_checked h).2.2

/-- Every program accepted by `compileFirToMutable` emits valid `repEnums` declarations. -/
theorem compileFirToMutable_default_enums_valid {F : Program}
    {P : IxCC.Own.Plain.Program} {prog : MutProgram Nat}
    (h : compileFirToMutable F = .ok (P, prog)) :
    checkMutDeclarations prog.enums = .ok () :=
  lowerOwnPlain_enums_valid (compileFirToMutable_checked h).2.2

/-- Every typechecked Goldilocks instantiation of a `compileFirToMutable` output satisfies
`PrimSpec.HasPrims`. -/
theorem compileFirToMutable_default_hasPrims {F : Program}
    {P : IxCC.Own.Plain.Program} {prog : MutProgram Nat}
    (h : compileFirToMutable F = .ok (P, prog))
    (htc : Aiur.Mutable.typecheck (prog.toField PrimSpec.GF) = .ok ()) :
    PrimSpec.HasPrims (prog.toField PrimSpec.GF) :=
  lowerOwnPlain_hasPrims (compileFirToMutable_checked h).2.2 htc

/-- `Aiur.Mutable.compileBytecode` preserves the source enum declarations verbatim. -/
theorem compileBytecode_preserves_enums {F : Type} [Field F] [DecidableEq F]
    {program : MutProgram F} {entries : List String} {bc : MutBytecode F}
    (h : Aiur.Mutable.compileBytecode program entries = .ok bc) :
    bc.enums = program.enums := by
  unfold Aiur.Mutable.compileBytecode at h
  split at h
  · simp at h
  · unfold Aiur.Mutable.compileBytecodeChecked at h
    split at h
    · simp [bind, Except.bind] at h
    · obtain ⟨_, _, h⟩ := Aiur.except_bind_ok.mp h
      obtain ⟨_, _, h⟩ := Aiur.except_bind_ok.mp h
      obtain ⟨_, _, h⟩ := Aiur.except_bind_ok.mp h
      obtain ⟨_, _, h⟩ := Aiur.except_bind_ok.mp h
      have hbc := Aiur.except_pure_ok.mp h
      subst hbc
      rfl

/-- Every bytecode carrying `repEnums ctors` reports `hasSliceOpsOrTypes = true` via
`ArrCell::Live(Field, Field, &mut [Val])`. -/
theorem hasSliceOpsOrTypes_of_enums_repEnums {F : Type} {bc : MutBytecode F}
    {ctors : List IxCC.Lam.CtorInfo} (he : bc.enums = repEnums ctors) :
    bc.hasSliceOpsOrTypes = true := by
  unfold MutBytecode.hasSliceOpsOrTypes
  rw [he]
  simp [repEnums, arrCellDecl, mutValSliceTy, MutTy.hasSlice]

/-- `Aiur.Mutable.Circuit.compile` propagates global `program.noMemoize` to `sys.noMemoize`. -/
theorem circuit_compile_preserves_noMemoize {F : Type} [Field F] [DecidableEq F]
    {program : MutProgram F} {sys : Aiur.Mutable.Circuit.MutSystem F}
    (h : Aiur.Mutable.Circuit.compile program = .ok sys) :
    sys.noMemoize = program.noMemoize := by
  unfold Aiur.Mutable.Circuit.compile at h
  obtain ⟨_, _, h⟩ := Aiur.except_bind_ok.mp h
  obtain ⟨_, _, h⟩ := Aiur.except_bind_ok.mp h
  obtain ⟨_, _, h⟩ := Aiur.except_bind_ok.mp h
  obtain ⟨_, _, h⟩ := Aiur.except_bind_ok.mp h
  have hsys := Aiur.except_pure_ok.mp h
  subst hsys
  rfl

/-- Every program accepted by `compileFirToMutable` and compiled to Goldilocks bytecode
preserves fail-closed Perceus ownership on `starkFirOpt F`
(`checkOwnedAuto = true`), global `noMemoize = true` across source and bytecode, zero
immutable pointers, `hasSliceOpsOrTypes = true`, and v3 bytecode format. -/
theorem compileFirToMutable_bytecode_invariants {F : Program}
    {P : IxCC.Own.Plain.Program} {prog : MutProgram Nat}
    {entries : List String} {bc : MutBytecode PrimSpec.GF}
    (hcomp : compileFirToMutable F = .ok (P, prog))
    (hbc : Aiur.Mutable.compileBytecode (prog.toField PrimSpec.GF) entries = .ok bc) :
    IxCC.Own.Plain.checkOwnedAuto (starkFirOpt F) P.bodies P.borrows P.uniqs = true ∧
    prog.noMemoize = true ∧
    (∀ func ∈ prog.functions, noImmutablePtrs func.body = true) ∧
    bc.noMemoize = true ∧
    bc.hasSliceOpsOrTypes = true ∧
    Aiur.Mutable.mutBytecodeVersion bc = 3 := by
  obtain ⟨hsrc, hown, hlow⟩ := compileFirToMutable_checked hcomp
  have hnm : prog.noMemoize = true := lowerOwnPlain_noMemoize hlow
  have hnoimm := lowerOwnPlain_default_noImmutablePtrs hlow
  have hbcNm : bc.noMemoize = true := by
    rw [Aiur.Mutable.compileBytecode_preserves_noMemoize hbc]
    exact hnm
  have hbcEnums : bc.enums = repEnums F.ctors := by
    rw [compileBytecode_preserves_enums hbc]
    simpa [MutProgram.toField, MutProgram.map, hsrc, starkFirOpt_ctors]
      using lowerOwnPlain_enums hlow
  have hslice : bc.hasSliceOpsOrTypes = true :=
    hasSliceOpsOrTypes_of_enums_repEnums hbcEnums
  have hver : Aiur.Mutable.mutBytecodeVersion bc = 3 :=
    (Aiur.Mutable.mutBytecodeVersion_eq_three_iff bc).mpr (by
      simp [MutBytecode.needsV3, hbcNm])
  exact ⟨hown, hnm, hnoimm, hbcNm, hslice, hver⟩

/-- Full end-to-end compilation invariants covering certified dead-JP erasure + DCE + Perceus
ownership, lowered `MutProgram`, Goldilocks v3 `MutBytecode` (`noMemoize = true`,
`hasSliceOpsOrTypes = true`), and compiled `Aiur.Mutable.Circuit.MutSystem`
(`sys.noMemoize = true`). -/
theorem compileFirToMutable_compiled_invariants {F : Program}
    {P : IxCC.Own.Plain.Program} {prog : MutProgram Nat}
    {entries : List String} {bc : MutBytecode PrimSpec.GF}
    {sys : Aiur.Mutable.Circuit.MutSystem PrimSpec.GF}
    (hcomp : compileFirToMutable F = .ok (P, prog))
    (hbc : Aiur.Mutable.compileBytecode (prog.toField PrimSpec.GF) entries = .ok bc)
    (hsys : Aiur.Mutable.Circuit.compile (prog.toField PrimSpec.GF) = .ok sys) :
    IxCC.Own.Plain.checkOwnedAuto (starkFirOpt F) P.bodies P.borrows P.uniqs = true ∧
    prog.noMemoize = true ∧
    (∀ func ∈ prog.functions, noImmutablePtrs func.body = true) ∧
    checkMutDeclarations prog.enums = .ok () ∧
    bc.noMemoize = true ∧
    bc.hasSliceOpsOrTypes = true ∧
    Aiur.Mutable.mutBytecodeVersion bc = 3 ∧
    sys.noMemoize = true := by
  obtain ⟨hown, hnm, hnoimm, hbcNm, hslice, hver⟩ :=
    compileFirToMutable_bytecode_invariants hcomp hbc
  have henums := compileFirToMutable_default_enums_valid hcomp
  have hsysNm : sys.noMemoize = true := by
    rw [circuit_compile_preserves_noMemoize hsys]
    exact hnm
  exact ⟨hown, hnm, hnoimm, henums, hbcNm, hslice, hver, hsysNm⟩

/-- Benchmark 1 (`fbipListFir`) full compilation, bytecode export, and circuit certificate. -/
theorem fbipList_compiled_invariants
    {P : IxCC.Own.Plain.Program} {prog : MutProgram Nat}
    {bc : MutBytecode PrimSpec.GF}
    {sys : Aiur.Mutable.Circuit.MutSystem PrimSpec.GF}
    (hcomp : compileFirToMutable fbipListFir = .ok (P, prog))
    (hbc : Aiur.Mutable.compileBytecode (prog.toField PrimSpec.GF) [entryName 0, entryName 1] =
      .ok bc)
    (hsys : Aiur.Mutable.Circuit.compile (prog.toField PrimSpec.GF) = .ok sys) :
    IxCC.Own.Plain.checkOwnedAuto (starkFirOpt fbipListFir) P.bodies P.borrows P.uniqs = true ∧
    prog.noMemoize = true ∧
    (∀ func ∈ prog.functions, noImmutablePtrs func.body = true) ∧
    checkMutDeclarations prog.enums = .ok () ∧
    bc.noMemoize = true ∧
    bc.hasSliceOpsOrTypes = true ∧
    Aiur.Mutable.mutBytecodeVersion bc = 3 ∧
    sys.noMemoize = true :=
  compileFirToMutable_compiled_invariants hcomp hbc hsys

/-- Benchmark 2 (`sharedReuseFir`) full compilation, bytecode export, and circuit certificate. -/
theorem sharedReuse_compiled_invariants
    {P : IxCC.Own.Plain.Program} {prog : MutProgram Nat}
    {bc : MutBytecode PrimSpec.GF}
    {sys : Aiur.Mutable.Circuit.MutSystem PrimSpec.GF}
    (hcomp : compileFirToMutable sharedReuseFir = .ok (P, prog))
    (hbc : Aiur.Mutable.compileBytecode (prog.toField PrimSpec.GF) [entryName 0] = .ok bc)
    (hsys : Aiur.Mutable.Circuit.compile (prog.toField PrimSpec.GF) = .ok sys) :
    IxCC.Own.Plain.checkOwnedAuto (starkFirOpt sharedReuseFir) P.bodies P.borrows P.uniqs = true ∧
    prog.noMemoize = true ∧
    (∀ func ∈ prog.functions, noImmutablePtrs func.body = true) ∧
    checkMutDeclarations prog.enums = .ok () ∧
    bc.noMemoize = true ∧
    bc.hasSliceOpsOrTypes = true ∧
    Aiur.Mutable.mutBytecodeVersion bc = 3 ∧
    sys.noMemoize = true :=
  compileFirToMutable_compiled_invariants hcomp hbc hsys

/-- Benchmark 3 (`fibFir`) full compilation, bytecode export, and circuit certificate. -/
theorem fib_compiled_invariants
    {P : IxCC.Own.Plain.Program} {prog : MutProgram Nat}
    {bc : MutBytecode PrimSpec.GF}
    {sys : Aiur.Mutable.Circuit.MutSystem PrimSpec.GF}
    (hcomp : compileFirToMutable fibFir = .ok (P, prog))
    (hbc : Aiur.Mutable.compileBytecode (prog.toField PrimSpec.GF) [entryName 0] = .ok bc)
    (hsys : Aiur.Mutable.Circuit.compile (prog.toField PrimSpec.GF) = .ok sys) :
    IxCC.Own.Plain.checkOwnedAuto (starkFirOpt fibFir) P.bodies P.borrows P.uniqs = true ∧
    prog.noMemoize = true ∧
    (∀ func ∈ prog.functions, noImmutablePtrs func.body = true) ∧
    checkMutDeclarations prog.enums = .ok () ∧
    bc.noMemoize = true ∧
    bc.hasSliceOpsOrTypes = true ∧
    Aiur.Mutable.mutBytecodeVersion bc = 3 ∧
    sys.noMemoize = true :=
  compileFirToMutable_compiled_invariants hcomp hbc hsys

/-- Benchmark 4 (`fbipArrayFir`) full compilation, bytecode export, and circuit certificate. -/
theorem fbipArray_compiled_invariants
    {P : IxCC.Own.Plain.Program} {prog : MutProgram Nat}
    {bc : MutBytecode PrimSpec.GF}
    {sys : Aiur.Mutable.Circuit.MutSystem PrimSpec.GF}
    (hcomp : compileFirToMutable fbipArrayFir = .ok (P, prog))
    (hbc : Aiur.Mutable.compileBytecode (prog.toField PrimSpec.GF) [entryName 0, entryName 1] =
      .ok bc)
    (hsys : Aiur.Mutable.Circuit.compile (prog.toField PrimSpec.GF) = .ok sys) :
    IxCC.Own.Plain.checkOwnedAuto (starkFirOpt fbipArrayFir) P.bodies P.borrows P.uniqs = true ∧
    prog.noMemoize = true ∧
    (∀ func ∈ prog.functions, noImmutablePtrs func.body = true) ∧
    checkMutDeclarations prog.enums = .ok () ∧
    bc.noMemoize = true ∧
    bc.hasSliceOpsOrTypes = true ∧
    Aiur.Mutable.mutBytecodeVersion bc = 3 ∧
    sys.noMemoize = true :=
  compileFirToMutable_compiled_invariants hcomp hbc hsys

/-- Benchmark 5 (`sizeClassDceJpFir`) full compilation, bytecode export, and circuit certificate. -/
theorem sizeClassDceJp_compiled_invariants
    {P : IxCC.Own.Plain.Program} {prog : MutProgram Nat}
    {bc : MutBytecode PrimSpec.GF}
    {sys : Aiur.Mutable.Circuit.MutSystem PrimSpec.GF}
    (hcomp : compileFirToMutable sizeClassDceJpFir = .ok (P, prog))
    (hbc : Aiur.Mutable.compileBytecode (prog.toField PrimSpec.GF) [entryName 0] = .ok bc)
    (hsys : Aiur.Mutable.Circuit.compile (prog.toField PrimSpec.GF) = .ok sys) :
    IxCC.Own.Plain.checkOwnedAuto (starkFirOpt sizeClassDceJpFir) P.bodies P.borrows P.uniqs = true ∧
    prog.noMemoize = true ∧
    (∀ func ∈ prog.functions, noImmutablePtrs func.body = true) ∧
    checkMutDeclarations prog.enums = .ok () ∧
    bc.noMemoize = true ∧
    bc.hasSliceOpsOrTypes = true ∧
    Aiur.Mutable.mutBytecodeVersion bc = 3 ∧
    sys.noMemoize = true :=
  compileFirToMutable_compiled_invariants hcomp hbc hsys

/-- Benchmark 1 (`fbipListFir`) structural & bytecode export certificate. -/
theorem fbipListFir_invariants
    {P : IxCC.Own.Plain.Program} {prog : MutProgram Nat}
    {bc : MutBytecode PrimSpec.GF}
    (hcomp : compileFirToMutable fbipListFir = .ok (P, prog))
    (hbc : Aiur.Mutable.compileBytecode (prog.toField PrimSpec.GF) [entryName 0, entryName 1] =
      .ok bc) :
    IxCC.Own.Plain.checkOwnedAuto (starkFirOpt fbipListFir) P.bodies P.borrows P.uniqs = true ∧
    prog.noMemoize = true ∧
    (∀ func ∈ prog.functions, noImmutablePtrs func.body = true) ∧
    bc.noMemoize = true ∧
    bc.hasSliceOpsOrTypes = true ∧
    Aiur.Mutable.mutBytecodeVersion bc = 3 :=
  compileFirToMutable_bytecode_invariants hcomp hbc

/-- Benchmark 2 (`sharedReuseFir`) structural certificate. -/
theorem sharedReuseFir_invariants
    {P : IxCC.Own.Plain.Program} {prog : MutProgram Nat}
    (hcomp : compileFirToMutable sharedReuseFir = .ok (P, prog)) :
    IxCC.Own.Plain.checkOwnedAuto (starkFirOpt sharedReuseFir) P.bodies P.borrows P.uniqs = true ∧
    prog.noMemoize = true ∧
    (∀ func ∈ prog.functions, noImmutablePtrs func.body = true) ∧
    checkMutDeclarations prog.enums = .ok () :=
  ⟨(compileFirToMutable_checked hcomp).2.1,
   compileFirToMutable_default_noMemoize hcomp,
   compileFirToMutable_default_noImmutablePtrs hcomp,
   compileFirToMutable_default_enums_valid hcomp⟩

/-- Benchmark 3 (`fibFir`) structural certificate. -/
theorem fibFir_invariants
    {P : IxCC.Own.Plain.Program} {prog : MutProgram Nat}
    (hcomp : compileFirToMutable fibFir = .ok (P, prog)) :
    IxCC.Own.Plain.checkOwnedAuto (starkFirOpt fibFir) P.bodies P.borrows P.uniqs = true ∧
    prog.noMemoize = true ∧
    (∀ func ∈ prog.functions, noImmutablePtrs func.body = true) ∧
    checkMutDeclarations prog.enums = .ok () :=
  ⟨(compileFirToMutable_checked hcomp).2.1,
   compileFirToMutable_default_noMemoize hcomp,
   compileFirToMutable_default_noImmutablePtrs hcomp,
   compileFirToMutable_default_enums_valid hcomp⟩

end IxCCAiur.Mutable.Examples
