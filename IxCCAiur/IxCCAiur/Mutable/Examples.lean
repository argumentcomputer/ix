import IxCCAiur.Mutable.Lower
import IxCC.Fir.Semantics
import Aiur.Mutable.Export
import Aiur.Mutable.Circuit.Compile

set_option autoImplicit false
set_option backward.do.legacy false

/-! # End-to-End Perceus/FBIP Benchmarks for Mutable Aiur (`IxCCAiur.Mutable.Examples`)

Concrete `IxCC.Fir.Program` benchmarks compiled end-to-end through `compileFirToMutable`
(fail-closed Perceus ownership via `IxCC.Own.Plain.checkOwnedAuto` + `lowerOwnPlain` with
`PrimSpec`'s 64-bit `Nat` / Stage-W1 `WordOp` pure primitives and `Runtime`'s dynamic
`MutSlice<Val>` `Array` helpers under global `MutProgram.noMemoize = true`):

1. **Global zero-memoization & zero immutable pointers:** every lowered program sets global
   `prog.noMemoize = true` (preserved through `compileBytecode` as `bc.noMemoize = true` with
   `bc.hasSliceOpsOrTypes = true` / v3 format, and through `Aiur.Mutable.Circuit.compile` as
   `sys.noMemoize = true`) and contains zero `.store`/`.load` instructions
   (`noImmutablePtrs func.body = true`).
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
   exercises `PrimSpec`'s 64-bit `Nat` helpers (`p_ble`, `p_sub`, `p_add`, range tables) under
   global `noMemoize = true` with 0 heap allocations (`ram.length = 1`).
5. **Benchmark 4 — `MutSlice<Val>` Dynamic `Array` + 64-bit `WordOp` FBIP (`fbipArrayFir`):**
   - `main0(n)`: builds an `Array` of `n` entries via `arrEmpty` + loop of `arrPush` (O(1)
     in-place + 2× geometric growth across `cap = 4 → 8`), updates every slot in-place via
     `arrSet` using 64-bit `UInt64` hash mixing (`word .w64 .mul`, `word .w64 .xor`,
     `word .w64 .shiftRight`, `word .w64 .land` with 63-bit constant `0x2545f4914f6cdd1d`),
     reads slots via O(1) `arrGet` + `arrSize`, pops in-place via `arrPop`, and returns the
     63-bit checksum (`< 2^63`) with 0 extra RAM allocations (`ram.length = 6` for `n = 4`,
     `14` for `n = 6`).
   - `main1(n)`: shared vs unique array `arrSet` (`rc = 2` CoW fallback once costing `n + 1`
     RAM words followed by `rc = 1` in-place `arrSet` costing 0 RAM words: `ram.length = 11`
     for `n = 4`, `21` for `n = 6`).
6. **Rust-compatible Goldilocks v3 `.ixa` + JSON export** (`fbipListBytecode`,
   `fbipListIxaBytes`, `fbipListJson`, `writeFbipFixture`, `fbipArrayBytecode`,
   `fbipArrayIxaBytes`, `fbipArrayJson`, `writeArrayFixture`) and `Aiur.Mutable.Circuit.compile`.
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
   costing `n + 1` RAM words and decrements `a` back to `rc = 1`, then updates slots `1..n-1`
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

/-! ## Inspection & Evaluation Helpers -/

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

/-- Run entry `entryIdx` of a compiled `MutProgram Nat` over `Goldilocks.F` with
`PrimSpec.primHints` and certified `gfNatDec`, returning `(output, heap.length, ram.length)`. -/
def runCompiledEntry (prog : MutProgram Nat) (entryIdx : Nat) (args : List Nat)
    (fuel : Nat := 20000) : Except String RunMetrics := do
  let fp := prog.toField PrimSpec.GF
  let hints := PrimSpec.primHints prog.enums
  let gfArgs : List (MutSourceValue PrimSpec.GF) :=
    args.map fun n => .field (n : PrimSpec.GF)
  match Aiur.Mutable.run fp (entryName entryIdx) gfArgs fuel hints gfNatDec with
  | .error e => throw s!"eval {entryName entryIdx} failed: {repr e}"
  | .ok (.field v, (heap, ram)) =>
    pure { output := ZMod.val v, heapLen := heap.length, ramLen := ram.length }
  | .ok (other, _) => throw s!"unexpected non-field result: {repr other}"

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

/-! ## Concrete `#guard` Checks — Benchmark 1 (`fbipListFir`) -/

private def fbipStaticChecks : Except String (Bool × Bool × Bool × Bool) := do
  let (P, prog) ← compileAndCheckGF fbipListFir
  let mapIncFbip := match P.bodies.get? 1 with
    | some body => hasResetAndReuse body
    | none => false
  let revGoFbip := match P.bodies.get? 2 with
    | some body => hasResetAndReuse body
    | none => false
  let noMemo := prog.noMemoize
  let noImmPtrs := prog.functions.all fun func => noImmutablePtrs func.body
  return (mapIncFbip, revGoFbip, noMemo, noImmPtrs)

#guard fbipStaticChecks == .ok (true, true, true, true)

private def fbipRunSuite :
    Except String (RunMetrics × RunMetrics × RunMetrics × RunMetrics) := do
  let (_, prog) ← compileFirToMutable fbipListFir
  let m0_5 ← runCompiledEntry prog 0 [5] 20000
  let m0_8 ← runCompiledEntry prog 0 [8] 20000
  let m1_5 ← runCompiledEntry prog 1 [5] 20000
  let m1_8 ← runCompiledEntry prog 1 [8] 20000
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
  let m ← runCompiledEntry prog 0 [4] 20000
  return (mapIncDynFbip, m)

-- n = 4: sum ys = 14, sum zs = 14, sum ws = 10 -> total = 38; heap = 0; ram = 9 (1 root + 2*4 cells)
#guard sharedReuseRunCheck == .ok (true, { output := 38, heapLen := 0, ramLen := 9 })

/-! ## Concrete `#guard` Checks — Benchmark 3 (`fibFir`) -/

private def fibRunSuite : Except String (RunMetrics × RunMetrics) := do
  let (_, prog) ← compileAndCheckGF fibFir
  let f7 ← runCompiledEntry prog 0 [7] 20000
  let f10 ← runCompiledEntry prog 0 [10] 40000
  return (f7, f10)

-- fib(7) = 13, fib(10) = 55, heap = 0, ram = 1 (only the root fl cell, 0 heap object allocations)
#guard fibRunSuite == .ok (
  { output := 13, heapLen := 0, ramLen := 1 },
  { output := 55, heapLen := 0, ramLen := 1 }
)

/-! ## Concrete `#guard` Checks — Benchmark 4 (`fbipArrayFir`) -/

private def fbipArrayStaticChecks : Except String (Bool × Bool × Bool × Bool) := do
  let (P, prog) ← compileAndCheckGF fbipArrayFir
  let noMemo := prog.noMemoize
  let noImmPtrs := prog.functions.all fun func => noImmutablePtrs func.body
  let hasArrOps := IxCC.Own.Plain.firHasArrPrim fbipArrayFir
  let mixArrOwnsParam0 := (P.borrows.getD 2 []).getD 0 true == false
  return (noMemo, noImmPtrs, hasArrOps, mixArrOwnsParam0)

#guard fbipArrayStaticChecks == .ok (true, true, true, true)

private def fbipArrayAgreementCheck : Except String Bool := do
  let (_, prog) ← compileFirToMutable fbipArrayFir
  -- main0(n): n = 0 (Arr0), n = 1 (pop to Arr0), n = 4 (exact initial cap), n = 6 (2× cap 4 → 8)
  for n in [0, 1, 4, 6] do
    let mOut ← evalMut prog 0 [n] 60000
    let fOut ← evalFirNat fbipArrayFir 0 [n] 60000
    if mOut != fOut || mOut >= fieldEntryLimit then
      throw s!"main0({n}) mismatch: mut={mOut}, fir={fOut}"
  -- main1(n): shared rc=2 CoW fallback followed by unique rc=1 in-place arrSet
  for n in [0, 1, 4, 6] do
    let mOut ← evalMut prog 1 [n] 60000
    let fOut ← evalFirNat fbipArrayFir 1 [n] 60000
    if mOut != fOut || mOut >= fieldEntryLimit then
      throw s!"main1({n}) mismatch: mut={mOut}, fir={fOut}"
  return true

#guard fbipArrayAgreementCheck == .ok true

private def fbipArrayMetricsCheck : Except String (List (Nat × Nat)) := do
  let (_, prog) ← compileFirToMutable fbipArrayFir
  let m0_4 ← runCompiledEntry prog 0 [4] 60000
  let m0_6 ← runCompiledEntry prog 0 [6] 60000
  let m1_4 ← runCompiledEntry prog 1 [4] 60000
  let m1_6 ← runCompiledEntry prog 1 [6] 60000
  return [
    (m0_4.heapLen, m0_4.ramLen),
    (m0_6.heapLen, m0_6.ramLen),
    (m1_4.heapLen, m1_4.ramLen),
    (m1_6.heapLen, m1_6.ramLen)
  ]

-- n = 4 (main0): heap = 0; ram = 6  (1 root fl + 1 Cell + 4-slot slice; 0 allocs in mixArr/pop)
-- n = 6 (main0): heap = 0; ram = 14 (1 root fl + 1 Cell + 4-slot + 8-slot 2× growth)
-- n = 4 (main1): heap = 0; ram = 11 (6  + 4-slot CoW clone + 1 Cell; rc=2 CoW once, rc=1 in-place)
-- n = 6 (main1): heap = 0; ram = 21 (14 + 6-slot CoW clone + 1 Cell; rc=2 CoW once, rc=1 in-place)
#guard fbipArrayMetricsCheck == .ok [(0, 6), (0, 14), (0, 11), (0, 21)]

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

def fbipArrayBytecode : Except String (MutBytecode PrimSpec.GF) := do
  let (_, prog) ← compileFirToMutable fbipArrayFir
  Aiur.Mutable.compileBytecode (prog.toField PrimSpec.GF) [entryName 0, entryName 1]

def fbipArrayIxaBytes : Except String ByteArray := do
  let bc ← fbipArrayBytecode
  Aiur.Mutable.encodeProgramBytes bc Aiur.Library.U32.Goldilocks.modulus ZMod.val

def fbipArrayJson : Except String String := do
  let bc ← fbipArrayBytecode
  Aiur.Mutable.toJsonString bc Aiur.Library.U32.Goldilocks.modulus ZMod.val

private def fbipExportCheck : Except String Bool := do
  let bc ← fbipListBytecode
  let ixa ← Aiur.Mutable.encodeProgramBytes bc Aiur.Library.U32.Goldilocks.modulus ZMod.val
  let json ← Aiur.Mutable.toJsonString bc Aiur.Library.U32.Goldilocks.modulus ZMod.val
  let magicOk := ixa.size > 8 && ixa.extract 0 8 == Aiur.Artifact.packageMagic
  let versionOk := Aiur.Mutable.mutBytecodeVersion bc == 3
  let noMemoOk := bc.noMemoize
  let sliceOk := bc.hasSliceOpsOrTypes
  let entriesOk := bc.entries.map Prod.fst == [entryName 0, entryName 1]
  let jsonOk := json.length > 0 && json.startsWith "{"
  return magicOk && versionOk && noMemoOk && sliceOk && entriesOk && jsonOk

#guard fbipExportCheck == .ok true

private def fbipArrayExportCheck : Except String Bool := do
  let bc ← fbipArrayBytecode
  let ixa ← Aiur.Mutable.encodeProgramBytes bc Aiur.Library.U32.Goldilocks.modulus ZMod.val
  let json ← Aiur.Mutable.toJsonString bc Aiur.Library.U32.Goldilocks.modulus ZMod.val
  let magicOk := ixa.size > 8 && ixa.extract 0 8 == Aiur.Artifact.packageMagic
  let versionOk := Aiur.Mutable.mutBytecodeVersion bc == 3
  let noMemoOk := bc.noMemoize
  let sliceOk := bc.hasSliceOpsOrTypes
  let entriesOk := bc.entries.map Prod.fst == [entryName 0, entryName 1]
  let jsonOk := json.length > 0 && json.startsWith "{"
  return magicOk && versionOk && noMemoOk && sliceOk && entriesOk && jsonOk

#guard fbipArrayExportCheck == .ok true

private def fbipCircuitCompileCheck : Except String Bool := do
  let (_, prog) ← compileFirToMutable fbipListFir
  match Aiur.Mutable.Circuit.compile (prog.toField PrimSpec.GF) with
  | .error e => throw s!"fbipListFir Circuit.compile failed: {repr e}"
  | .ok sys =>
    pure (sys.chips.length == prog.functions.length && sys.noMemoize)

#guard fbipCircuitCompileCheck == .ok true

private def sharedReuseCircuitCompileCheck : Except String Bool := do
  let (_, prog) ← compileFirToMutable sharedReuseFir
  match Aiur.Mutable.Circuit.compile (prog.toField PrimSpec.GF) with
  | .error e => throw s!"sharedReuseFir Circuit.compile failed: {repr e}"
  | .ok sys =>
    pure (sys.chips.length == prog.functions.length && sys.noMemoize)

#guard sharedReuseCircuitCompileCheck == .ok true

private def fibCircuitCompileCheck : Except String Bool := do
  let (_, prog) ← compileFirToMutable fibFir
  match Aiur.Mutable.Circuit.compile (prog.toField PrimSpec.GF) with
  | .error e => throw s!"fibFir Circuit.compile failed: {repr e}"
  | .ok sys =>
    pure (sys.chips.length == prog.functions.length && sys.noMemoize)

#guard fibCircuitCompileCheck == .ok true

private def fbipArrayCircuitCompileCheck : Except String Bool := do
  let (_, prog) ← compileFirToMutable fbipArrayFir
  match Aiur.Mutable.Circuit.compile (prog.toField PrimSpec.GF) with
  | .error e => throw s!"fbipArrayFir Circuit.compile failed: {repr e}"
  | .ok sys =>
    pure (sys.chips.length == prog.functions.length && sys.noMemoize)

#guard fbipArrayCircuitCompileCheck == .ok true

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
`ObjBody::Arr(Field, &mut [Val])`. -/
theorem hasSliceOpsOrTypes_of_enums_repEnums {F : Type} {bc : MutBytecode F}
    {ctors : List IxCC.Lam.CtorInfo} (he : bc.enums = repEnums ctors) :
    bc.hasSliceOpsOrTypes = true := by
  unfold MutBytecode.hasSliceOpsOrTypes
  rw [he]
  simp [repEnums, objBodyDecl, mutValSliceTy, MutTy.hasSlice]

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
preserves fail-closed Perceus ownership (`checkOwnedAuto = true`), global `noMemoize = true`
across source and bytecode, zero immutable pointers, `hasSliceOpsOrTypes = true`, and v3
bytecode format. -/
theorem compileFirToMutable_bytecode_invariants {F : Program}
    {P : IxCC.Own.Plain.Program} {prog : MutProgram Nat}
    {entries : List String} {bc : MutBytecode PrimSpec.GF}
    (hcomp : compileFirToMutable F = .ok (P, prog))
    (hbc : Aiur.Mutable.compileBytecode (prog.toField PrimSpec.GF) entries = .ok bc) :
    IxCC.Own.Plain.checkOwnedAuto F P.bodies P.borrows P.uniqs = true ∧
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
    simpa [MutProgram.toField, MutProgram.map, hsrc] using lowerOwnPlain_enums hlow
  have hslice : bc.hasSliceOpsOrTypes = true :=
    hasSliceOpsOrTypes_of_enums_repEnums hbcEnums
  have hver : Aiur.Mutable.mutBytecodeVersion bc = 3 :=
    (Aiur.Mutable.mutBytecodeVersion_eq_three_iff bc).mpr (by
      simp [MutBytecode.needsV3, hbcNm])
  exact ⟨hown, hnm, hnoimm, hbcNm, hslice, hver⟩

/-- Full end-to-end compilation invariants covering Perceus ownership, lowered `MutProgram`,
Goldilocks v3 `MutBytecode` (`noMemoize = true`, `hasSliceOpsOrTypes = true`), and compiled
`Aiur.Mutable.Circuit.MutSystem` (`sys.noMemoize = true`). -/
theorem compileFirToMutable_compiled_invariants {F : Program}
    {P : IxCC.Own.Plain.Program} {prog : MutProgram Nat}
    {entries : List String} {bc : MutBytecode PrimSpec.GF}
    {sys : Aiur.Mutable.Circuit.MutSystem PrimSpec.GF}
    (hcomp : compileFirToMutable F = .ok (P, prog))
    (hbc : Aiur.Mutable.compileBytecode (prog.toField PrimSpec.GF) entries = .ok bc)
    (hsys : Aiur.Mutable.Circuit.compile (prog.toField PrimSpec.GF) = .ok sys) :
    IxCC.Own.Plain.checkOwnedAuto F P.bodies P.borrows P.uniqs = true ∧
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
    IxCC.Own.Plain.checkOwnedAuto fbipListFir P.bodies P.borrows P.uniqs = true ∧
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
    IxCC.Own.Plain.checkOwnedAuto sharedReuseFir P.bodies P.borrows P.uniqs = true ∧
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
    IxCC.Own.Plain.checkOwnedAuto fibFir P.bodies P.borrows P.uniqs = true ∧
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
    IxCC.Own.Plain.checkOwnedAuto fbipArrayFir P.bodies P.borrows P.uniqs = true ∧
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
    IxCC.Own.Plain.checkOwnedAuto fbipListFir P.bodies P.borrows P.uniqs = true ∧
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
    IxCC.Own.Plain.checkOwnedAuto sharedReuseFir P.bodies P.borrows P.uniqs = true ∧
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
    IxCC.Own.Plain.checkOwnedAuto fibFir P.bodies P.borrows P.uniqs = true ∧
    prog.noMemoize = true ∧
    (∀ func ∈ prog.functions, noImmutablePtrs func.body = true) ∧
    checkMutDeclarations prog.enums = .ok () :=
  ⟨(compileFirToMutable_checked hcomp).2.1,
   compileFirToMutable_default_noMemoize hcomp,
   compileFirToMutable_default_noImmutablePtrs hcomp,
   compileFirToMutable_default_enums_valid hcomp⟩

end IxCCAiur.Mutable.Examples
