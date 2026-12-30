import Aiur.Execution.CleanRoomInterp
import Aiur.MultiStarkSpec
import Aiur.Optimized.DegreeBudget
import Aiur.Optimized.ExactCompleteness
import Aiur.Optimized.Split
import Aiur.Optimized.Vectorize
import Aiur.Optimized.Vectorize.Plan
import Aiur.Tiling.Enables
import Aiur.Tiling.VectorRom
import Aiur.Trace.Export
import Aiur.Trace.ExportCodec
import Mathlib.Algebra.Field.ZMod

/-!
# Runtime Smoke Tests Migrated from Production `Aiur` Modules

Houses all 194 executable smoke tests and negative controls migrated out of the
11 strict production `Aiur/Aiur/` modules so they run natively in compiled
`aiur_tests` rather than inside Lean's bytecode VM during elaboration:

1. `Aiur.Execution.CleanRoomInterp` (39 checks)
2. `Aiur.MultiStarkSpec` (1 check)
3. `Aiur.Optimized.DegreeBudget` (19 checks)
4. `Aiur.Optimized.ExactCompleteness` (1 check)
5. `Aiur.Optimized.Split` (4 checks)
6. `Aiur.Optimized.Vectorize` (13 checks)
7. `Aiur.Optimized.Vectorize.Plan` (41 checks)
8. `Aiur.Tiling.Enables` (24 checks)
9. `Aiur.Tiling.VectorRom` (12 checks)
10. `Aiur.Trace.Export` (12 checks)
11. `Aiur.Trace.ExportCodec` (28 checks)
-/

namespace AiurProdGuardTests

private def check (label : String) (cond : Bool) : IO Nat := do
  unless cond do
    throw (IO.userError s!"AiurProdGuardTests FAILED: {label}")
  return 1

/-! ## 1. `Aiur.Execution.CleanRoomInterp` (39 checks) -/

namespace CleanRoom

open Aiur Aiur.Execution Aiur.Execution.CleanRoom

private def tcoSumBytecode : Bytecode Fp := {
  functions := [{
    name := "tco_sum"
    params := [.field, .field]
    result := .field
    registers := 5
    code := #[
      .branch [(0, 0)] 2,          -- pc 0: if n == 0 fallthrough else pc 2
      .ret [1],                    -- pc 1: return acc
      .literal 2 1,                -- pc 2: r2 = 1
      .binary 3 .sub 0 2,          -- pc 3: r3 = n - 1
      .binary 4 .add 1 0,          -- pc 4: r4 = acc + n
      .call 0 [3, 4] [4],          -- pc 5: tail call tco_sum(r3, r4)
      .ret [4]                     -- pc 6: return r4
    ]
  }]
  enums := []
  tables := []
  maps := []
  entries := [("tco_sum", 0)]
}

private def mutualTcoBytecode : Bytecode Fp := {
  functions := [
    { name := "is_even"
      params := [.field]
      result := .field
      registers := 4
      code := #[
        .branch [(0, 0)] 3,
        .literal 1 1,
        .ret [1],
        .literal 2 1,
        .binary 3 .sub 0 2,
        .call 1 [3] [3],
        .copy [1] [3],
        .jump 8,
        .ret [1]
      ] },
    { name := "is_odd"
      params := [.field]
      result := .field
      registers := 4
      code := #[
        .branch [(0, 0)] 3,
        .literal 1 0,
        .ret [1],
        .literal 2 1,
        .binary 3 .sub 0 2,
        .call 0 [3] [3],
        .ret [3]
      ] }
  ]
  enums := []
  tables := []
  maps := []
  entries := [("is_even", 0), ("is_odd", 1)]
}

private def fibBytecode : Bytecode Fp := {
  functions := [{
    name := "fib"
    params := [.field]
    result := .field
    registers := 7
    code := #[
      .branch [(0, 0)] 2,       -- if n == 0 -> ret 0
      .ret [0],
      .branch [(0, 1)] 4,       -- if n == 1 -> ret 1
      .ret [0],
      .literal 1 1,
      .binary 2 .sub 0 1,       -- r2 = n - 1
      .call 0 [2] [3],          -- r3 = fib(n - 1)
      .literal 4 2,
      .binary 5 .sub 0 4,       -- r5 = n - 2
      .call 0 [5] [6],          -- r6 = fib(n - 2)
      .binary 6 .add 3 6,       -- r6 = r3 + r6
      .ret [6]
    ]
  }]
  enums := []
  tables := []
  maps := []
  entries := [("fib", 0)]
}

private def cycleBytecode : Bytecode Fp := {
  functions := [{
    name := "cycle"
    params := [.field]
    result := .field
    registers := 2
    code := #[.call 0 [0] [1], .ret [1]]
  }]
  enums := [], tables := [], maps := [], entries := [("cycle", 0)]
}

private def romBytecode : Bytecode Fp := {
  functions := [
    { name := "loaded"
      params := [.ptr (.tuple [.field, .field])]
      result := .field
      registers := 4
      code := #[
        .load (.tuple [.field, .field]) 0 [1, 2],
        .binary 3 .add 1 2,
        .ret [3]
      ] },
    { name := "memory"
      params := [.field]
      result := .tuple [.field, .field]
      registers := 8
      code := #[
        .literal 1 1,
        .binary 2 .add 0 1,                           -- r2 = x + 1
        .store (.tuple [.field, .field]) [0, 2] 3,    -- p = &[x, x+1] (mult=1)
        .store (.tuple [.field, .field]) [0, 2] 4,    -- q = &[x, x+1] (interned hit, mult=2)
        .ptrEq 5 3 4,                                 -- ptrEq(p, q) == 1
        .call 0 [3] [6],                              -- loaded(p) (loads ROM -> mult=3)
        .call 0 [4] [7],                              -- loaded(q) (cache hit! loaded mult=2)
        .binary 6 .add 6 7,
        .ret [6, 5]
      ] }
  ]
  enums := [], tables := [], maps := [], entries := [("memory", 1)]
}

private def ioBytecode : Bytecode Fp := {
  functions := [{
    name := "io_roundtrip"
    params := [.field]
    result := .tuple [.field, .field, .field]
    registers := 12
    code := #[
      .literal 1 7,        -- channel = 7
      .literal 2 1,        -- keyLen = 1
      .literal 3 99,       -- key = [99]
      .literal 4 111,      -- payload[0] = 111
      .hint (.tuple [.field, .field]) (.tuple [.field, .field, .field, .field, .field])
            [1, 2, 3, 4, 0] [5, 6] "io.write",
      .hint (.tuple [.field, .field]) (.tuple [.field, .field]) [1, 3] [7, 8] "io.get_info",
      .assertEq [5, 6] [7, 8] { message := some "io info mismatch", runtimeCheck := true },
      .hint (.tuple [.field, .field]) (.tuple [.field, .field]) [1, 7] [9, 10] "io.read",
      .binary 5 .add 7 2,
      .hint .field (.tuple [.field, .field]) [1, 5] [11] "stark.io.read1",
      .ret [9, 10, 11]
    ]
  }]
  enums := [], tables := [], maps := [], entries := [("io_roundtrip", 0)]
}

private def assertEqBytecode : Bytecode Fp := {
  functions := [{
    name := "check_four"
    params := [.field]
    result := .field
    registers := 3
    code := #[
      .literal 1 4,
      .assertEq [0] [1] { message := some "expected four", runtimeCheck := true },
      .literal 2 9,
      .ret [2]
    ]
  }]
  enums := [], tables := [], maps := [], entries := [("check_four", 0)]
}

private def sampleProgram : Program Fp := {
  functions := [
    { name := "sq"
      params := [("x", .field)]
      result := .field
      body := .binary .mul (.var "x") (.var "x") },
    { name := "main"
      params := [("a", .field), ("b", .field)]
      result := .field
      body :=
        .letValue (.bind "s") (.call "sq" [.var "a"])
          (.matchValue (.var "b") [
            (.literal 0, .var "s"),
            (.wildcard, .binary .add (.var "s") (.call "sq" [.var "b"]))
          ]) }
  ]
}

def run : IO Nat := do
  let mut n := 0
  -- 1. Goldilocks `Fp` arithmetic & Fermat `inv`
  n := n + (← check "CleanRoom.fp_add_wrap" ((Fp.ofNat (goldilocksP - 1)).add (Fp.ofNat 1) == 0))
  n := n + (← check "CleanRoom.fp_sub_wrap" ((Fp.ofNat 0).sub (Fp.ofNat 1) == Fp.ofNat (goldilocksP - 1)))
  n := n + (← check "CleanRoom.fp_inv_7" ((Fp.ofNat 7).mul (Fp.ofNat 7).inv == 1))
  n := n + (← check "CleanRoom.fp_inv_p_minus_1" ((Fp.ofNat (goldilocksP - 1)).mul (Fp.ofNat (goldilocksP - 1)).inv == 1))
  n := n + (← check "CleanRoom.fp_inv_2_32" ((Fp.ofNat (2 ^ 32)).mul (Fp.ofNat (2 ^ 32)).inv == 1))
  n := n + (← check "CleanRoom.fp_inv_large" ((Fp.ofNat (2 ^ 63 + 1234567)).mul (Fp.ofNat (2 ^ 63 + 1234567)).inv == 1))
  n := n + (← check "CleanRoom.fp_inv_0" ((Fp.ofNat 0).inv == 0))
  n := n + (← check "CleanRoom.fp_div_0" ((Fp.ofNat 5).div? (Fp.ofNat 0) == none))
  n := n + (← check "CleanRoom.fp_eqZero" ((Fp.ofNat 0).eqZero == 1 && (Fp.ofNat 42).eqZero == 0))
  -- 2. All 13 `U8` DirectMapOps + out-of-range fail-closed
  n := n + (← check "CleanRoom.map_fromField_ok" (evalDirectMap .fromField #[Fp.ofNat 200] == .ok (200, #[Fp.ofNat 200])))
  n := n + (← check "CleanRoom.map_fromField_oob" ((evalDirectMap .fromField #[Fp.ofNat 256]).isOk == false))
  n := n + (← check "CleanRoom.map_rangePair" (evalDirectMap .rangePair #[Fp.ofNat 3, Fp.ofNat 5] == .ok (3 * 256 + 5, #[])))
  n := n + (← check "CleanRoom.map_rawXor" (evalDirectMap .rawXor #[Fp.ofNat 0xAA, Fp.ofNat 0x55] == .ok (0xAA * 256 + 0x55, #[Fp.ofNat 0xFF])))
  n := n + (← check "CleanRoom.map_rawAnd" (evalDirectMap .rawAnd #[Fp.ofNat 0xF0, Fp.ofNat 0x3C] == .ok (0xF0 * 256 + 0x3C, #[Fp.ofNat 0x30])))
  n := n + (← check "CleanRoom.map_rawOr" (evalDirectMap .rawOr #[Fp.ofNat 0xF0, Fp.ofNat 0x0F] == .ok (0xF0 * 256 + 0x0F, #[Fp.ofNat 0xFF])))
  n := n + (← check "CleanRoom.map_rawLt" (evalDirectMap .rawLt #[Fp.ofNat 10, Fp.ofNat 20] == .ok (10 * 256 + 20, #[1])))
  n := n + (← check "CleanRoom.map_rawAdd" (evalDirectMap .rawAdd #[Fp.ofNat 200, Fp.ofNat 100] == .ok (200 * 256 + 100, #[Fp.ofNat 44, 1])))
  n := n + (← check "CleanRoom.map_rawSub" (evalDirectMap .rawSub #[Fp.ofNat 10, Fp.ofNat 20] == .ok (10 * 256 + 20, #[Fp.ofNat 246, 1])))
  n := n + (← check "CleanRoom.map_rawMul" (evalDirectMap .rawMul #[Fp.ofNat 20, Fp.ofNat 20] == .ok (20 * 256 + 20, #[Fp.ofNat 144, 1])))
  n := n + (← check "CleanRoom.map_rawXorSplit4" (evalDirectMap .rawXorSplit4 #[Fp.ofNat 0xAB, Fp.ofNat 0x00] == .ok (0xAB * 256, #[Fp.ofNat 0x0A, Fp.ofNat 0xB0])))
  n := n + (← check "CleanRoom.map_rawXorSplit7" (evalDirectMap .rawXorSplit7 #[Fp.ofNat 0x85, Fp.ofNat 0x00] == .ok (0x85 * 256, #[Fp.ofNat 1, Fp.ofNat 10])))
  n := n + (← check "CleanRoom.map_rawSumByte" (evalDirectMap .rawSumByte #[Fp.ofNat 513] == .ok (513, #[Fp.ofNat 1])))
  n := n + (← check "CleanRoom.map_rawBitDecomp" (evalDirectMap .rawBitDecomp #[Fp.ofNat 0b10110010] == .ok (0b10110010, #[0, 1, 0, 0, 1, 1, 0, 1])))
  -- 3. `U32` / `U64` / `IxCC` Direct Hints
  n := n + (← check "CleanRoom.hint_u32_bytes" (evalBuiltinHint "u32.bytes" #[Fp.ofNat 0x12345678] 4 == some (.ok #[Fp.ofNat 0x78, Fp.ofNat 0x56, Fp.ofNat 0x34, Fp.ofNat 0x12])))
  n := n + (← check "CleanRoom.hint_u32_sub" (evalBuiltinHint "u32.sub" #[Fp.ofNat 1, Fp.ofNat 2] 4 == some (.ok #[Fp.ofNat 0xFF, Fp.ofNat 0xFF, Fp.ofNat 0xFF, Fp.ofNat 0xFF])))
  n := n + (← check "CleanRoom.hint_u32_add" (evalBuiltinHint "u32.add" #[Fp.ofNat 0xFF, 0, 0, 0, 1, 0, 0, 0] 4 == some (.ok #[0, 1, 0, 0])))
  n := n + (← check "CleanRoom.hint_u32_add3" (evalBuiltinHint "u32.add3" #[Fp.ofNat 0xFF, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0] 4 == some (.ok #[2, 1, 0, 0])))
  n := n + (← check "CleanRoom.hint_u64_add2" (evalBuiltinHint "u64.add2"
    #[Fp.ofNat 0xFF, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0] 8 ==
    some (.ok #[1, 1, 0, 0, 0, 0, 0, 0])))
  n := n + (← check "CleanRoom.hint_divmod" (evalBuiltinHint "ixcc.divmod" #[Fp.ofNat 100, Fp.ofNat 7] 2 == some (.ok #[Fp.ofNat 14, Fp.ofNat 2])))
  n := n + (← check "CleanRoom.hint_divmod_zero" (evalBuiltinHint "ixcc.divmod" #[Fp.ofNat 100, Fp.ofNat 0] 2 == some (.ok #[0, Fp.ofNat 100])))
  -- 4. Deep `NoMemo` TCO loop
  n := n + (← check "CleanRoom.tco_sum_100k" (
    match runBytecode tcoSumBytecode "tco_sum" #[Fp.ofNat 100_000, 0]
        { fuel := 700_000, maxFrameDepth := 8, policy := fun _ => .noMemo } with
    | .ok res =>
      res.output == #[Fp.ofNat 5_000_050_000] &&
      res.maxStackDepth == 1 &&
      res.tcoJumps == 100_000
    | .error _ => false))
  -- 5. Mutual `NoMemo` TCO loop
  n := n + (← check "CleanRoom.mutual_tco_100k" (
    match runBytecode mutualTcoBytecode "is_even" #[Fp.ofNat 100_000]
        { fuel := 700_000, maxFrameDepth := 4, policy := fun _ => .noMemo } with
    | .ok res =>
      res.output == #[1] && res.maxStackDepth == 1 && res.tcoJumps == 100_000
    | .error _ => false))
  -- 6. `Memo` deduplication + exact multiplicity counts + cycle rejection
  n := n + (← check "CleanRoom.fib15_memo" (
    match runBytecode fibBytecode "fib" #[Fp.ofNat 15] with
    | .ok res =>
      let q15 := res.queries.find? (fun q => q.args == #[Fp.ofNat 15])
      let q13 := res.queries.find? (fun q => q.args == #[Fp.ofNat 13])
      let q2  := res.queries.find? (fun q => q.args == #[Fp.ofNat 2])
      res.output == #[Fp.ofNat 610] &&
      res.queries.size == 16 &&
      (q15.map (·.multiplicity)) == some 1 &&
      (q13.map (·.multiplicity)) == some 2 &&
      (q2.map (·.multiplicity)) == some 2
    | .error _ => false))
  n := n + (← check "CleanRoom.cycle_rejected" (
    match runBytecode cycleBytecode "cycle" #[1] with
    | .error (.recursiveCycle "cycle" 0 "cycle") => true
    | _ => false))
  -- 7. Interned ROM `Store` / `Load` / `PtrEq` + memoized call multiplicity
  n := n + (← check "CleanRoom.rom_interning" (
    match runBytecode romBytecode "memory" #[Fp.ofNat 4] with
    | .ok res =>
      let qLoaded := res.queries.find? (fun q => q.name == "loaded")
      res.output == #[Fp.ofNat 18, 1] &&
      res.memory.size == 1 &&
      res.memory[0]!.multiplicity == 3 &&
      (qLoaded.map (·.multiplicity)) == some 2
    | .error _ => false))
  -- 8. `IOBuffer` read/write + OOB fail-closed
  n := n + (← check "CleanRoom.io_buffer_roundtrip" (
    match runBytecode ioBytecode "io_roundtrip" #[Fp.ofNat 222] with
    | .ok res =>
      res.output == #[Fp.ofNat 111, Fp.ofNat 222, Fp.ofNat 222] &&
      res.ioBuffer.ioGetInfo (Fp.ofNat 7) #[Fp.ofNat 99] == some { idx := 0, len := 2 } &&
      res.ioBuffer.ioRead (Fp.ofNat 7) 0 2 == .ok #[Fp.ofNat 111, Fp.ofNat 222] &&
      !(res.ioBuffer.ioRead (Fp.ofNat 7) 1 5).isOk
    | .error _ => false))
  -- 9. `AssertEq` fail-closed negative control
  n := n + (← check "CleanRoom.assertEq_control" (
    (match runBytecode assertEqBytecode "check_four" #[Fp.ofNat 4] with
     | .ok res => res.output == #[Fp.ofNat 9]
     | .error _ => false) &&
    (match runBytecode assertEqBytecode "check_four" #[Fp.ofNat 3] with
     | .error (.assertionFailed "check_four" 1 (some "expected four")) => true
     | _ => false)))
  -- 10. Differential agreement: `runProgram` vs `evalCleanProgram`
  n := n + (← check "CleanRoom.differential_eval" (
    match runProgram sampleProgram "main" #[Fp.ofNat 5, Fp.ofNat 12],
          evalCleanProgram sampleProgram "main" [.field (Fp.ofNat 5), .field (Fp.ofNat 12)] 100 with
    | .ok bcRes, .ok (.field cleanVal, _) =>
      bcRes.output == #[cleanVal] && cleanVal == Fp.ofNat 169
    | _, _ => false))
  -- 11. Stage-1 `evalTraceSteps` on `Aiur.Trace.Operation`
  n := n + (← check "CleanRoom.evalTraceSteps" (
    let steps : Array (Aiur.Trace.Step Fp) := #[
      ⟨0, .assign [1] [.add (.var 0) (.const (Fp.ofNat 3))]⟩,
      ⟨0, .inverse 2 (.var 1)⟩,
      ⟨0, .assign [3] [.mul (.var 1) (.var 2)]⟩
    ]
    let scopes : Array (Aiur.Optimized.Scope Fp) := #[⟨.const 1, []⟩]
    match evalTraceSteps steps scopes #[Fp.ofNat 4, 0, 0, 0] {} {} {} with
    | .ok w => w[1]! == Fp.ofNat 7 && w[3]! == 1
    | .error _ => false))
  return n

end CleanRoom

/-! ## 2. `Aiur.MultiStarkSpec` (1 check) -/

namespace MultiStarkSpec

open Aiur Aiur.MultiStarkSpec

private def testFriAwareRetuneSpecParity : Bool :=
  let linPush (col : Nat) : AirLookup Library.U32.Goldilocks.F :=
    AirLookup.push (.main 0) [.main col]
  let quadPush (col : Nat) : AirLookup Library.U32.Goldilocks.F :=
    AirLookup.push (.main 0) [.mul (.main col) (.main col)]
  let mk (w : Nat) (ls : List (AirLookup Library.U32.Goldilocks.F)) :=
    compileCircuit { name := "t", mainWidth := w, lookups := ls } 3
  let c10 := mk 2 (List.replicate 10 (linPush 1))
  let c11 := mk 2 (List.replicate 11 (linPush 1))
  let c20 := mk 2 (List.replicate 20 (linPush 1))
  let c6q := mk 3 (List.replicate 6 (quadPush 1))
  let cMix := mk 4 [linPush 1, quadPush 2, linPush 3]
  let runFft (c : CompiledCircuit Library.U32.Goldilocks.F) :=
    retuneWithPolicy c 4 3 false 128 .fftDominance
  let runFri (c : CompiledCircuit Library.U32.Goldilocks.F) :=
    retuneWithPolicy c 4 3 false 128 .friAware
  let summary (c : CompiledCircuit Library.U32.Goldilocks.F) :=
    (c.lookupGroupSize, c.quotientDegree, c.stage2Width)
  let friDelta11 :=
    friOpeningBytes 18 2 3 false 128 - friOpeningBytes 9 4 3 false 128
  let friDelta20 :=
    friOpeningBytes 30 2 3 false 128 - friOpeningBytes 15 4 3 false 128
  friDelta11 == 3360 && friDelta20 == 9792 &&
    summary (runFft c10) == (2, 2, 15) && summary (runFri c10) == (2, 2, 15) &&
    summary (runFft c11) == (2, 2, 18) && summary (runFri c11) == (4, 4, 9) &&
    summary (runFft c20) == (2, 2, 30) && summary (runFri c20) == (4, 4, 15) &&
    summary (runFft c6q) == (1, 2, 18) && summary (runFri c6q) == (2, 4, 9) &&
    runFft c10 == retune c10 4 3 &&
    runFft c11 == retune c11 4 3 &&
    runFft c20 == retune c20 4 3 &&
    runFft c6q == retune c6q 4 3 &&
    runFft cMix == retune cMix 4 3 &&
    runFri cMix == retune cMix 4 3

def run : IO Nat :=
  check "MultiStarkSpec.testFriAwareRetuneSpecParity" testFriAwareRetuneSpecParity

end MultiStarkSpec

/-! ## 3. `Aiur.Optimized.DegreeBudget` (19 checks) -/

namespace DegreeBudget

open Aiur Aiur.Circuit Aiur.Optimized Aiur.MultiStarkSpec Aiur.Optimized.DegreeBudget

private def sbox5ScopedChip : ScopedChip Library.U32.Goldilocks.F :=
  let x : Optimized.Polynomial Library.U32.Goldilocks.F := .var 0
  let y : Optimized.Polynomial Library.U32.Goldilocks.F := .var 1
  let x2 := Optimized.Polynomial.mul x x
  let x4 := Optimized.Polynomial.mul x2 x2
  let x5 := Optimized.Polynomial.mul x4 x
  let callSlot (k : Nat) : Call Library.U32.Goldilocks.F :=
    ⟨0, "helper", [WireValue.field (.var 0)], WireValue.field (2 + k)⟩
  { name := "sbox5_with_lookups"
    inputs := [WireValue.field 0]
    output := WireValue.field 1
    roles := #[.input, .output, .auxiliary 0, .auxiliary 0, .auxiliary 0,
               .auxiliary 0, .auxiliary 0, .auxiliary 0]
    aliases := Array.replicate 8 none
    scopes := #[⟨.const 1, []⟩]
    equations := #[⟨0, .sub x5 y⟩]
    calls := #[(callSlot 0), (callSlot 1), (callSlot 2), (callSlot 3), (callSlot 4), (callSlot 5)]
    cells := #[]
    choices := #[] }

private def powChain (x : Optimized.Polynomial Library.U32.Goldilocks.F) : Nat → Optimized.Polynomial Library.U32.Goldilocks.F
  | 0 => x
  | n + 1 => .mul x (powChain x n)

private def sbox9SumChip (lanes : Nat) : ScopedChip Library.U32.Goldilocks.F :=
  let inputs := (List.range lanes).map fun k => WireValue.field k
  let roles := (Array.replicate lanes Role.input) ++ #[Role.output]
  let sumPow : Optimized.Polynomial Library.U32.Goldilocks.F :=
    (List.range lanes).foldl (fun acc k => .add acc (powChain (.var k) 8)) (.const 0)
  { name := s!"sbox9_sum_{lanes}"
    inputs
    output := WireValue.field lanes
    roles
    aliases := Array.replicate (lanes + 1) none
    scopes := #[⟨.const 1, []⟩]
    equations := #[⟨0, .sub sumPow (.var lanes)⟩]
    calls := #[]
    cells := #[]
    choices := #[] }

private def sbox9ColsFor (lanes deg : Nat) : Nat :=
  match layOut { maxDegree := deg } (sbox9SumChip lanes) with
  | .ok l => l.chip.numVars
  | .error _ => 999

private def sbox9AutoDeg (lanes logBlowup : Nat) : Nat :=
  match layOutQuotientAware (sbox9SumChip lanes) logBlowup {} v6ExtDegree false with
  | .ok (cfg, _, _) => cfg.maxDegree
  | .error _ => 0

def run : IO Nat := do
  let mut n := 0
  n := n + (← check "DegreeBudget.maxDeg_lb1_nonzk" (maxConstraintDegreeForBlowup 1 false == 3))
  n := n + (← check "DegreeBudget.maxDeg_lb2_nonzk" (maxConstraintDegreeForBlowup 2 false == 5))
  n := n + (← check "DegreeBudget.maxDeg_lb3_nonzk" (maxConstraintDegreeForBlowup 3 false == 9))
  n := n + (← check "DegreeBudget.maxDeg_lb2_zk" (maxConstraintDegreeForBlowup 2 true == 4))
  n := n + (← check "DegreeBudget.maxDeg_lb3_zk" (maxConstraintDegreeForBlowup 3 true == 8))
  n := n + (← check "DegreeBudget.cand_lb1_nonzk" (candidateMaxDegrees 1 false == [3]))
  n := n + (← check "DegreeBudget.cand_lb2_nonzk" (candidateMaxDegrees 2 false == [3, 4, 5]))
  n := n + (← check "DegreeBudget.cand_lb3_nonzk" (candidateMaxDegrees 3 false == [3, 4, 5, 9]))
  n := n + (← check "DegreeBudget.cand_lb2_zk" (candidateMaxDegrees 2 true == [3, 4]))
  n := n + (← check "DegreeBudget.cand_lb3_zk" (candidateMaxDegrees 3 true == [3, 4, 8]))
  let sbox5Deg3Cols : Nat :=
    match layOut { maxDegree := 3 } sbox5ScopedChip with
    | .ok l => l.chip.numVars
    | .error _ => 999
  let sbox5Deg5Cols : Nat :=
    match layOut { maxDegree := 5 } sbox5ScopedChip with
    | .ok l => l.chip.numVars
    | .error _ => 999
  let sbox5AutoChoice : Nat × Nat × Nat :=
    match layOutQuotientAware sbox5ScopedChip 2 {} v6ExtDegree false with
    | .ok (cfg, laid, rep) => (cfg.maxDegree, laid.chip.numVars, rep.quotientDegree)
    | .error _ => (0, 999, 0)
  n := n + (← check "DegreeBudget.sbox5_lt" (sbox5Deg5Cols < sbox5Deg3Cols))
  n := n + (← check "DegreeBudget.sbox5_deg5_cols" (sbox5Deg5Cols == 8))
  n := n + (← check "DegreeBudget.sbox5_deg3_cols" (sbox5Deg3Cols == 10))
  n := n + (← check "DegreeBudget.sbox5_auto" (sbox5AutoChoice == (5, 8, 4)))
  n := n + (← check "DegreeBudget.sbox9_16_9_lt_5" (sbox9ColsFor 16 9 < sbox9ColsFor 16 5))
  n := n + (← check "DegreeBudget.sbox9_16_5_lt_3" (sbox9ColsFor 16 5 < sbox9ColsFor 16 3))
  n := n + (← check "DegreeBudget.sbox9_16_9_cols" (sbox9ColsFor 16 9 == 17))
  n := n + (← check "DegreeBudget.sbox9_auto_1" (sbox9AutoDeg 1 3 == 3))
  n := n + (← check "DegreeBudget.sbox9_auto_16" (sbox9AutoDeg 16 3 == 9))
  return n

end DegreeBudget

/-! ## 4. `Aiur.Optimized.ExactCompleteness` (1 check) -/

namespace ExactCompleteness

open Aiur Aiur.Optimized

def run : IO Nat :=
  check "ExactCompleteness.sq6_ptrEq_pipeline" (
    match Modules.prepare sq6PtrEqProgram ["A::f"] with
    | .error _ => false
    | .ok prepared =>
      match prepared.compileOptimized {} with
      | .error _ => false
      | .ok compiled =>
        match Physical.prepare compiled.circuit.artifact with
        | .error _ => false
        | .ok _ =>
          !compiled.specialized.program.ptrEqFree &&
          match prepared.run "A::f" [] 20 with
          | .ok res => decide (res = (.ptr .field 0, [.field 42]))
          | .error _ => false)

end ExactCompleteness

/-! ## 5. `Aiur.Optimized.Split` (4 checks) -/

namespace Split

open Aiur Aiur.Circuit Aiur.Optimized Aiur.Optimized.Split

private abbrev GF := Library.U32.Goldilocks.F

private def wideMixedChip : Chip GF :=
  let x : ArithExpr GF := .var 0
  let y : ArithExpr GF := .var 1
  let out : ArithExpr GF := .var 2
  let auxFast : ArithExpr GF := .var 3
  let sFast : ArithExpr GF := .var 4
  let sCold : ArithExpr GF := .var 5
  let c0 : ArithExpr GF := .var 6
  let c1 : ArithExpr GF := .var 7
  let coldChain : List (ArithExpr GF) :=
    (List.range 17).map fun k =>
      let prev : ArithExpr GF := if k == 0 then x else .var (7 + k)
      let cur : ArithExpr GF := .var (8 + k)
      .mul sCold (.sub cur (.add prev (.const 1)))
  let constraints : List (ArithExpr GF) :=
    [ .mul sFast (.sub sFast (.const 1)),
      .mul sCold (.sub sCold (.const 1)),
      .mul sFast sCold,
      .sub (.add sFast sCold) (.const 1),
      .mul sFast (.sub auxFast (.mul x y)),
      .mul sFast (.sub out (.add auxFast (.const 1))),
      .mul c0 (.sub c0 (.const 1)),
      .mul c1 (.sub c1 (.const 1)),
      .mul c0 c1,
      .sub (.add (.add (.const 0) c0) c1) sCold,
      .mul c0 (.sub out (.add (.var 24) (.var 25))),
      .mul c1 (.sub out (.add (.var 24) (.var 26)))
    ] ++ coldChain
  let sends : List (Send GF) :=
    [ ⟨"cold_helper", [WireValue.field (.var 24)], WireValue.field 25, c0⟩,
      ⟨"cold_helper", [WireValue.field (.var 24)], WireValue.field 26, c1⟩ ]
  let memory : List (MemoryLookup GF) :=
    [ ⟨x, WireValue.field (.var 24), sCold⟩ ]
  { name := "mixed_dispatch"
    inputs := [WireValue.field 0, WireValue.field 1]
    output := WireValue.field (.var 2)
    numVars := 27
    constraints
    sends
    memory }

private def coldHelperChip : Chip GF :=
  { name := "cold_helper"
    inputs := [WireValue.field 0]
    output := WireValue.field (.var 1)
    numVars := 2
    constraints := [.sub (.var 1) (.add (.var 0) (.const 10))]
    sends := []
    memory := [] }

private def mixedSystem : Circuit.System GF :=
  { chips := [wideMixedChip, coldHelperChip] }

private def elimSelChip : Chip GF :=
  let b : ArithExpr GF := .var 2
  let notB : ArithExpr GF := .sub (.const 1) b
  { name := "elim_sel_chip"
    inputs := [WireValue.field 0]
    output := WireValue.field (.var 1)
    numVars := 6
    constraints :=
      [ .mul b (.sub b (.const 1)),
        .mul b (.sub (.var 1) (.add (.var 0) (.const 1))),
        .mul notB (.sub (.var 3) (.mul (.var 0) (.var 0))),
        .mul notB (.sub (.var 4) (.mul (.var 3) (.var 0))),
        .mul notB (.sub (.var 5) (.add (.var 4) (.const 7))),
        .mul notB (.sub (.var 1) (.var 5)) ]
    sends := []
    memory := [] }

private def mkFastOrigRow (x y : GF) : Row GF :=
  let aux := x * y
  let out := aux + 1
  ⟨"mixed_dispatch", [x, y, out, aux, 1, 0] ++ List.replicate 21 0⟩

private def mkColdOrigRow (x y : GF) : Row GF :=
  let chain : List GF := (List.range 17).map fun k => x + ((k + 1 : Nat) : GF)
  let v24 : GF := x + (17 : GF)
  let v25 : GF := v24 + (10 : GF)
  let out : GF := v24 + v25
  ⟨"mixed_dispatch", [x, y, out, 0, 0, 1, 1, 0] ++ chain ++ [v25, 0]⟩

private def testRom : WireROM GF :=
  ⟨[((2 : GF), WireValue.field (19 : GF))]⟩

def run : IO Nat := do
  let mut n := 0
  let splitEntry? : Option (SplitChipEntry GF) :=
    splitChip wideMixedChip (.var 4) (.var 5)
  let splitWidths : Nat × Nat × Nat × Nat × Nat × Nat :=
    match splitEntry? with
    | none => (0, 0, 0, 0, 0, 0)
    | some e =>
        (e.orig.numVars, e.fast.numVars, e.cold.numVars,
         e.fast.sends.length + e.fast.memory.length,
         e.cold.sends.length + e.cold.memory.length,
         if checkSplit e.orig e.fast e.cold then 1 else 0)
  n := n + (← check "Split.splitWidths" (splitWidths == (27, 4, 24, 0, 3, 1)))
  let elimSelSplitOk : Bool :=
    match splitChip elimSelChip (.var 2) (.sub (.const 1) (.var 2)) with
    | none => false
    | some e => e.fast.numVars == 2 && e.cold.numVars == 5 && checkSplit e.orig e.fast e.cold
  n := n + (← check "Split.elimSelSplitOk" (elimSelSplitOk == true))
  let coldCallTest : Bool :=
    match splitSystem mixedSystem [("mixed_dispatch", .var 4, .var 5)] with
    | none => false
    | some sys =>
        let origFastRows := List.replicate 99 (mkFastOrigRow 3 5)
        let origColdRows := [mkColdOrigRow 2 0, ⟨"cold_helper", [19, 29]⟩]
        let entryFast : Message GF := ⟨"mixed_dispatch", [WireValue.field 3, WireValue.field 5], WireValue.field 16⟩
        let entryCold : Message GF := ⟨"mixed_dispatch", [WireValue.field 2, WireValue.field 0], WireValue.field 48⟩
        let weightedOrig : List (WeightedRow GF) :=
          ⟨mkColdOrigRow 2 0, 1⟩ :: ⟨⟨"cold_helper", [19, 29]⟩, 1⟩ :: []
        let weightedSplit := sys.splitWeightedRowsFromSource weightedOrig
        let singleFastOrig := [mkFastOrigRow 3 5]
        let singleFastSplit := sys.splitRowsFromSource singleFastOrig
        let batchOrig := origFastRows ++ origColdRows
        let batchSplit := sys.splitRowsFromSource batchOrig
        (mixedSystem.check testRom entryFast singleFastOrig == .ok ()) &&
        (sys.check testRom entryFast singleFastSplit == .ok ()) &&
        (mixedSystem.check testRom entryFast (sys.liftRowsToSource singleFastSplit) == .ok ()) &&
        (mixedSystem.checkMemo testRom entryCold weightedOrig == .ok ()) &&
        (sys.checkMemo testRom entryCold weightedSplit == .ok ()) &&
        (mixedSystem.checkMemo testRom entryCold (sys.liftWeightedRowsToSource weightedSplit) == .ok ()) &&
        (traceCells batchOrig == 2702) &&
        (traceCells batchSplit == 422)
  n := n + (← check "Split.coldCallTest" (coldCallTest == true))
  let negativeControlsPass : Bool :=
    match splitEntry? with
    | none => false
    | some e =>
        let badFastDropConstraint : Chip GF := { e.fast with constraints := [] }
        let badColdDropSend : Chip GF := { e.cold with sends := [] }
        let badOrigNonExcl : Chip GF :=
          { e.orig with constraints := e.orig.constraints.drop 4 }
        !(checkSplitWith e.witness e.orig badFastDropConstraint e.cold) &&
        !(checkSplit e.orig badFastDropConstraint e.cold) &&
        !(checkSplitWith e.witness e.orig e.fast badColdDropSend) &&
        !(checkSplit e.orig e.fast badColdDropSend) &&
        !(checkSplitWith e.witness badOrigNonExcl e.fast e.cold) &&
        !(checkSplit badOrigNonExcl e.fast e.cold)
  n := n + (← check "Split.negativeControlsPass" (negativeControlsPass == true))
  return n

end Split

/-! ## 6. `Aiur.Optimized.Vectorize` (13 checks) -/

namespace Vectorize

open Aiur Aiur.Circuit Aiur.Optimized Aiur.Optimized.Vectorize

private abbrev GF := Library.U32.Goldilocks.F

private def stepChip9 : Chip GF :=
  let n : ArithExpr GF := .var 0
  let acc : ArithExpr GF := .var 1
  let out : ArithExpr GF := .var 2
  let isBase : ArithExpr GF := .var 3
  let isStep : ArithExpr GF := .var 4
  let nInv : ArithExpr GF := .var 5
  let nSq : ArithExpr GF := .var 6
  let romVal : ArithExpr GF := .var 7
  let recOut : ArithExpr GF := .var 8
  let sel : ArithExpr GF := .add isBase isStep
  { name := "step9"
    inputs := [WireValue.field 0, WireValue.field 1]
    output := WireValue.field out
    numVars := 9
    constraints :=
      [ .mul isBase (.sub isBase (.const 1)),
        .mul isStep (.sub isStep (.const 1)),
        .mul isBase isStep,
        .mul isBase n,
        .mul isStep (.sub (.mul n nInv) (.const 1)),
        .mul isStep (.sub nSq (.mul n n)),
        .mul isBase (.sub out (.add acc romVal)),
        .mul isStep (.sub out recOut) ]
    sends :=
      [ ⟨"step9",
          [WireValue.field (.sub n (.const 1)),
           WireValue.field (.add (.add acc nSq) romVal)],
          WireValue.field 8,
          isStep⟩ ]
    memory :=
      [ ⟨isBase, WireValue.field romVal, sel⟩ ] }

private def stepSystem9 : Circuit.System GF :=
  { chips := [stepChip9] }

private def stepRom9 : WireROM GF :=
  ⟨[((0 : GF), WireValue.field (5 : GF)),
    ((1 : GF), WireValue.field (11 : GF))]⟩

private def mkStep9Trace (N : Nat) : List (Row GF) × GF :=
  let rec go (k : Nat) (acc : GF) : List (Row GF) × GF :=
    match k with
    | 0 =>
        let romVal : GF := 11
        let out : GF := acc + romVal
        ([⟨"step9", [0, acc, out, 1, 0, 0, 0, romVal, 0]⟩], out)
    | k' + 1 =>
        let nf : GF := ((k' + 1 : Nat) : GF)
        let nSq : GF := nf * nf
        let romVal : GF := 5
        let nextAcc : GF := acc + nSq + romVal
        let (tailRows, finalOut) := go k' nextAcc
        let row : Row GF := ⟨"step9", [nf, acc, finalOut, 0, 1, nf⁻¹, nSq, romVal, finalOut]⟩
        (row :: tailRows, finalOut)
  match N with
  | 0 => ([], 0)
  | n + 1 => go n 0

private def hotLeafChip : Chip GF :=
  let a : ArithExpr GF := .var 0
  let b : ArithExpr GF := .var 1
  let out : ArithExpr GF := .var 2
  let sel : ArithExpr GF := .var 3
  { name := "hot_leaf"
    inputs := [WireValue.field 0, WireValue.field 1]
    output := WireValue.field out
    numVars := 4
    constraints :=
      [ .mul sel (.sub sel (.const 1)),
        .mul sel (.sub out (.add (.mul a b) (.const 1))) ]
    sends := []
    memory := [] }

private def callerChip : Chip GF :=
  let r0 : ArithExpr GF := .var 1
  let r1 : ArithExpr GF := .var 2
  let r2 : ArithExpr GF := .var 3
  let r3 : ArithExpr GF := .var 4
  let r4 : ArithExpr GF := .var 5
  let r5 : ArithExpr GF := .var 6
  let out : ArithExpr GF := .var 7
  { name := "caller"
    inputs := [WireValue.field 0]
    output := WireValue.field out
    numVars := 8
    constraints :=
      [ .sub out (.add (.add (.add r0 r1) (.add r2 r3)) (.add r4 r5)) ]
    sends :=
      [ ⟨"hot_leaf", [WireValue.field (.const 2), WireValue.field (.const 3)], WireValue.field 1, .const 1⟩,
        ⟨"hot_leaf", [WireValue.field (.const 2), WireValue.field (.const 3)], WireValue.field 2, .const 1⟩,
        ⟨"hot_leaf", [WireValue.field (.const 2), WireValue.field (.const 3)], WireValue.field 3, .const 1⟩,
        ⟨"hot_leaf", [WireValue.field (.const 4), WireValue.field (.const 5)], WireValue.field 4, .const 1⟩,
        ⟨"hot_leaf", [WireValue.field (.const 4), WireValue.field (.const 5)], WireValue.field 5, .const 1⟩,
        ⟨"hot_leaf", [WireValue.field (.const 6), WireValue.field (.const 7)], WireValue.field 6, .const 1⟩ ]
    memory := [] }

private def mixedMemoSystem : Circuit.System GF :=
  { chips := [callerChip, hotLeafChip] }

def run : IO Nat := do
  let mut n := 0
  let vec4Chip : Chip GF := vectorizeChip stepChip9 4
  let vec8Chip : Chip GF := vectorizeChip stepChip9 8
  n := n + (← check "Vectorize.stepChip9_wellFormed" (stepChip9.wellFormed == true))
  n := n + (← check "Vectorize.stepChip9_zeroSilent" (isZeroSilent stepChip9 == true))
  n := n + (← check "Vectorize.stepChip9_numVars" (stepChip9.numVars == 9))
  n := n + (← check "Vectorize.stepChip9_deg" (maxConstraintDegree stepChip9 == 3))
  n := n + (← check "Vectorize.vec4_check" (checkVectorize stepChip9 vec4Chip 4 == true))
  n := n + (← check "Vectorize.vec4_numVars" (vec4Chip.numVars == 36))
  n := n + (← check "Vectorize.vec4_deg" (maxConstraintDegree vec4Chip == 3))
  n := n + (← check "Vectorize.vec8_check" (checkVectorize stepChip9 vec8Chip 8 == true))
  n := n + (← check "Vectorize.vec8_numVars" (vec8Chip.numVars == 72))
  n := n + (← check "Vectorize.vec8_deg" (maxConstraintDegree vec8Chip == 3))
  let smokeTestK4AndK8 : Bool :=
    match vectorizeSystem stepSystem9 [("step9", 4)],
          vectorizeSystem stepSystem9 [("step9", 8)] with
    | some sys4, some sys8 =>
        let (rows100, out100) := mkStep9Trace 100
        let entry100 : Message GF :=
          ⟨"step9", [WireValue.field (99 : GF), WireValue.field (0 : GF)], WireValue.field out100⟩
        let packed4 := sys4.packRowsFromSource rows100
        let lifted4 := sys4.liftRowsToSource packed4
        let wRows100 : List (WeightedRow GF) := rows100.map (⟨·, 1⟩)
        let wPacked4 := sys4.packWeightedRowsFromSource wRows100
        let wLifted4 := sys4.liftWeightedRowsToSource wPacked4
        let (rows103, out103) := mkStep9Trace 103
        let entry103 : Message GF :=
          ⟨"step9", [WireValue.field (102 : GF), WireValue.field (0 : GF)], WireValue.field out103⟩
        let packed8 := sys8.packRowsFromSource rows103
        let lifted8 := sys8.liftRowsToSource packed8
        let wRows103 : List (WeightedRow GF) := rows103.map (⟨·, 1⟩)
        let wPacked8 := sys8.packWeightedRowsFromSource wRows103
        let wLifted8 := sys8.liftWeightedRowsToSource wPacked8
        let tailLaneOk : Bool :=
          match packed8.getLast? with
          | some (.vec lastRow activeMask) =>
              (activeMask == [true, true, true, true, true, true, true, false]) &&
                ((unpackLaneRow "step9" 9 lastRow 7).values == List.replicate 9 (0 : GF))
          | _ => false
        (rows100.length == 100) &&
        (packed4.length == 25) &&
        (vecRowCount "step9#vec4" packed4 == 25) &&
        (lifted4.length == 100) &&
        (stepSystem9.check stepRom9 entry100 rows100 == .ok ()) &&
        (sys4.check stepRom9 entry100 packed4 == .ok ()) &&
        (stepSystem9.check stepRom9 entry100 lifted4 == .ok ()) &&
        (stepSystem9.checkMemo stepRom9 entry100 wRows100 == .ok ()) &&
        (sys4.checkMemo stepRom9 entry100 wPacked4 == .ok ()) &&
        (stepSystem9.checkMemo stepRom9 entry100 wLifted4 == .ok ()) &&
        (rows103.length == 103) &&
        (packed8.length == 13) &&
        (vecRowCount "step9#vec8" packed8 == 13) &&
        (lifted8.length == 103) &&
        tailLaneOk &&
        (stepSystem9.check stepRom9 entry103 rows103 == .ok ()) &&
        (sys8.check stepRom9 entry103 packed8 == .ok ()) &&
        (stepSystem9.check stepRom9 entry103 lifted8 == .ok ()) &&
        (stepSystem9.checkMemo stepRom9 entry103 wRows103 == .ok ()) &&
        (sys8.checkMemo stepRom9 entry103 wPacked8 == .ok ()) &&
        (stepSystem9.checkMemo stepRom9 entry103 wLifted8 == .ok ())
    | _, _ => false
  n := n + (← check "Vectorize.smokeTestK4AndK8" (smokeTestK4AndK8 == true))
  let weightedMemoMultiplicityTest : Bool :=
    match vectorizeSystem mixedMemoSystem [("hot_leaf", 4)] with
    | none => false
    | some sys =>
        let emptyRom : WireROM GF := ⟨[]⟩
        let entry : Message GF := ⟨"caller", [WireValue.field (0 : GF)], WireValue.field (106 : GF)⟩
        let srcWeighted : List (WeightedRow GF) :=
          [ ⟨⟨"caller", [0, 7, 7, 7, 21, 21, 43, 106]⟩, 1⟩,
            ⟨⟨"hot_leaf", [2, 3, 7, 1]⟩, 3⟩,
            ⟨⟨"hot_leaf", [4, 5, 21, 1]⟩, 2⟩,
            ⟨⟨"hot_leaf", [6, 7, 43, 1]⟩, 1⟩ ]
        let packed := sys.packWeightedRowsFromSource srcWeighted
        let lifted := sys.liftWeightedRowsToSource packed
        let multsAndTailOk : Bool :=
          match packed.getLast? with
          | some (.vec vrow mults) =>
              (mults == [some 3, some 2, some 1, none]) &&
                ((unpackLaneRow "hot_leaf" 4 vrow 3).values == List.replicate 4 (0 : GF))
          | _ => false
        (isZeroSilent hotLeafChip) &&
        (weightedVecRowCount "hot_leaf#vec4" packed == 1) &&
        (packed.length == 2) &&
        multsAndTailOk &&
        (mixedMemoSystem.checkMemo emptyRom entry srcWeighted == .ok ()) &&
        (sys.checkMemo emptyRom entry packed == .ok ()) &&
        (mixedMemoSystem.checkMemo emptyRom entry lifted == .ok ())
  n := n + (← check "Vectorize.weightedMemoMultiplicityTest" (weightedMemoMultiplicityTest == true))
  let negativeControlsPass : Bool :=
    let badDropConstraint : Chip GF :=
      { vec4Chip with constraints := vec4Chip.constraints.dropLast }
    let badDropSend : Chip GF :=
      { vec4Chip with sends := vec4Chip.sends.dropLast }
    let badWrongShift : Chip GF :=
      let corruptedConstraints :=
        (List.range 4).flatMap fun j =>
          let off := if j == 1 then 10 else j * stepChip9.numVars
          stepChip9.constraints.map (shiftExpr off)
      { vec4Chip with constraints := corruptedConstraints }
    let badDropMemory : Chip GF :=
      { vec4Chip with memory := vec4Chip.memory.dropLast }
    let badWrongWidth : Chip GF :=
      { vec4Chip with numVars := 37 }
    !(checkVectorize stepChip9 badDropConstraint 4) &&
    !(checkVectorize stepChip9 badDropSend 4) &&
    !(checkVectorize stepChip9 badWrongShift 4) &&
    !(checkVectorize stepChip9 badDropMemory 4) &&
    !(checkVectorize stepChip9 badWrongWidth 4) &&
    !(checkVectorize stepChip9 (vectorizeChip stepChip9 0) 0)
  n := n + (← check "Vectorize.negativeControlsPass" (negativeControlsPass == true))
  return n

end Vectorize

/-! ## 7. `Aiur.Optimized.Vectorize.Plan` (41 checks) -/

namespace VectorizePlan

open Aiur Aiur.Circuit Aiur.Optimized Aiur.Optimized.Vectorize

private abbrev GF := Library.U32.Goldilocks.F

private def narrowChip8 : Chip GF :=
  let a : ArithExpr GF := .var 0
  let b : ArithExpr GF := .var 1
  let out : ArithExpr GF := .var 2
  let t0 : ArithExpr GF := .var 3
  let t1 : ArithExpr GF := .var 4
  let t2 : ArithExpr GF := .var 5
  let t3 : ArithExpr GF := .var 6
  let sel : ArithExpr GF := .var 7
  { name := "narrow8"
    inputs := [WireValue.field 0, WireValue.field 1]
    output := WireValue.field out
    numVars := 8
    constraints :=
      [ .mul sel (.sub sel (.const 1)),
        .mul sel (.sub t0 (.mul a b)),
        .mul sel (.sub t1 (.add t0 a)),
        .mul sel (.sub t2 (.add t1 b)),
        .mul sel (.sub t3 (.add t2 (.const 1))),
        .mul sel (.sub out t3) ]
    sends := []
    memory := [] }

private def cappedChip22 : Chip GF :=
  let sel : ArithExpr GF := .var 21
  let eq1 := (List.range 20).map fun i =>
    ArithExpr.mul sel (.sub (.var (i + 1)) (.add (.var i) (.const 1)))
  let eq2 := (List.range 4).map fun i =>
    ArithExpr.mul sel (.sub (.var (i + 2)) (.add (.var i) (.const 2)))
  let deg3 : ArithExpr GF :=
    .mul sel (.sub (.var 2) (.mul (.var 0) (.var 1)))
  let sends := (List.range 3).map fun i =>
    Send.mk "narrow8" [WireValue.field (.var i), WireValue.field (.var (i + 1))]
      (WireValue.field (i + 2)) sel
  { name := "capped22"
    inputs := [WireValue.field 0]
    output := WireValue.field (.var 20)
    numVars := 22
    constraints := .mul sel (.sub sel (.const 1)) :: deg3 :: (eq1 ++ eq2)
    sends := sends
    memory := [] }

private def wideChip34 : Chip GF :=
  let sel : ArithExpr GF := .var 33
  { name := "wide34"
    inputs := [WireValue.field 0]
    output := WireValue.field (.var 1)
    numVars := 34
    constraints :=
      [ .mul sel (.sub sel (.const 1)),
        .mul sel (.sub (.var 1) (.add (.var 0) (.const 1))) ]
    sends := []
    memory := [] }

private def demoSystem : Circuit.System GF :=
  { chips := [narrowChip8, cappedChip22, wideChip34] }

private def demoId : String → Except String Nat
  | "narrow8" => .ok 0
  | "capped22" => .ok 1
  | "wide34" => .ok 2
  | s => .error s

private def demoCallableId : String → Nat
  | "narrow8" => 0
  | "capped22" => 1
  | "wide34" => 2
  | _ => 99

def run : IO Nat := do
  let mut n := 0
  -- 1. `lowerVectorizedChip` structural widths, lookup counts, and K=1 equality
  let narrowAct := Activation.compile narrowChip8
  let narrowVec4 := lowerVectorizedChip demoCallableId narrowAct narrowChip8.numVars 4
  n := n + (← check "VectorizePlan.k1_eq" ((lowerVectorizedChip demoCallableId narrowAct narrowChip8.numVars 1 ==
    MultiStarkSpec.lowerSingleChip demoCallableId narrowAct narrowChip8.numVars) == true))
  n := n + (← check "VectorizePlan.vec4_width" (narrowVec4.mainWidth == 40))
  n := n + (← check "VectorizePlan.vec4_lookups" (narrowVec4.lookups.length == 4))
  n := n + (← check "VectorizePlan.vec4_deg" (maxAirDegree narrowVec4.constraints ==
    maxAirDegree (MultiStarkSpec.lowerSingleChip demoCallableId narrowAct narrowChip8.numVars).constraints))
  -- 2. `selectChipLanes` on narrow, slot-capped, wide, entry, cold
  let decNarrowPinned :=
    selectChipLanes ({ slotMode := .pinned } : VectorizeConfig) demoCallableId narrowChip8 false (some 65536)
  let decCappedPinned :=
    selectChipLanes ({ slotMode := .pinned } : VectorizeConfig) demoCallableId cappedChip22 false (some 65536)
  let decCappedStreamed :=
    selectChipLanes ({ slotMode := .streamed } : VectorizeConfig) demoCallableId cappedChip22 false (some 65536)
  let decWidePinned :=
    selectChipLanes ({ slotMode := .pinned } : VectorizeConfig) demoCallableId wideChip34 false (some 65536)
  let decEntryPinned :=
    selectChipLanes ({ slotMode := .pinned } : VectorizeConfig) demoCallableId narrowChip8 true (some 65536)
  let decColdPinned :=
    selectChipLanes ({ slotMode := .pinned } : VectorizeConfig) demoCallableId narrowChip8 false (some 64)
  n := n + (← check "VectorizePlan.narrowPinned_lanes" (decNarrowPinned.chosenLanes == 4))
  n := n + (← check "VectorizePlan.narrowPinned_slots" (decNarrowPinned.estSlots < 195))
  n := n + (← check "VectorizePlan.narrowPinned_fft" (decNarrowPinned.vecFft < decNarrowPinned.origFft))
  n := n + (← check "VectorizePlan.narrowPinned_q" (decNarrowPinned.vecQuotient ≤ decNarrowPinned.origQuotient))
  n := n + (← check "VectorizePlan.cappedPinned_lanes" (decCappedPinned.chosenLanes == 2))
  n := n + (← check "VectorizePlan.cappedPinned_slots" (decCappedPinned.estSlots < 195))
  n := n + (← check "VectorizePlan.cappedPinned_fft" (decCappedPinned.vecFft < decCappedPinned.origFft))
  n := n + (← check "VectorizePlan.cappedStreamed_lanes" (decCappedStreamed.chosenLanes == 4))
  n := n + (← check "VectorizePlan.cappedStreamed_slots" (decCappedStreamed.estSlots < 195))
  n := n + (← check "VectorizePlan.cappedStreamed_fft" (decCappedStreamed.vecFft < decCappedPinned.vecFft))
  n := n + (← check "VectorizePlan.widePinned_lanes" (decWidePinned.chosenLanes == 1))
  n := n + (← check "VectorizePlan.entryPinned_lanes" (decEntryPinned.chosenLanes == 1))
  n := n + (← check "VectorizePlan.coldPinned_lanes" (decColdPinned.chosenLanes == 1))
  -- 2b. `K = 8`, `K = 16`, wider `maxNarrowMainWidth`
  let decNarrow8Streamed :=
    selectChipLanes
      ({ slotMode := .streamed, candidateLanes := candidateLanesForMax 8 } : VectorizeConfig)
      demoCallableId narrowChip8 false (some 65536)
  let decNarrow16Streamed :=
    selectChipLanes
      ({ slotMode := .streamed, candidateLanes := candidateLanesForMax 16 } : VectorizeConfig)
      demoCallableId narrowChip8 false (some 65536)
  let decWide60Streamed :=
    selectChipLanes
      ({ slotMode := .streamed, maxNarrowMainWidth := 60,
         candidateLanes := candidateLanesForMax 8 } : VectorizeConfig)
      demoCallableId wideChip34 false (some 65536)
  n := n + (← check "VectorizePlan.candLanes_16" (candidateLanesForMax 16 == [16, 8, 4, 2]))
  n := n + (← check "VectorizePlan.candLanes_8" (candidateLanesForMax 8 == [8, 4, 2]))
  n := n + (← check "VectorizePlan.candLanes_4" (candidateLanesForMax 4 == [4, 2]))
  n := n + (← check "VectorizePlan.candLanes_2" (candidateLanesForMax 2 == [2]))
  n := n + (← check "VectorizePlan.candLanes_1" (candidateLanesForMax 1 == []))
  n := n + (← check "VectorizePlan.narrow8_lanes" (decNarrow8Streamed.chosenLanes == 8))
  n := n + (← check "VectorizePlan.narrow8_slots" (decNarrow8Streamed.estSlots < 195))
  n := n + (← check "VectorizePlan.narrow8_fft" (decNarrow8Streamed.vecFft < decNarrowPinned.vecFft))
  n := n + (← check "VectorizePlan.narrow8_q" (decNarrow8Streamed.vecQuotient ≤ decNarrow8Streamed.origQuotient))
  n := n + (← check "VectorizePlan.narrow16_lanes" (decNarrow16Streamed.chosenLanes == 16))
  n := n + (← check "VectorizePlan.narrow16_width" (decNarrow16Streamed.vecMainWidth == 160))
  n := n + (← check "VectorizePlan.narrow16_slots" (decNarrow16Streamed.estSlots < 195))
  n := n + (← check "VectorizePlan.narrow16_fft" (decNarrow16Streamed.vecFft < decNarrow8Streamed.vecFft))
  n := n + (← check "VectorizePlan.wide60_lanes" (decWide60Streamed.chosenLanes == 4))
  n := n + (← check "VectorizePlan.wide60_slots" (decWide60Streamed.estSlots < 195))
  n := n + (← check "VectorizePlan.wide60_fft" (decWide60Streamed.vecFft < decWide60Streamed.origFft))
  n := n + (← check "VectorizePlan.wide60_q" (decWide60Streamed.vecQuotient ≤ 2))
  -- 2c. Aggregation-priced vectorization
  let decNarrowAggrLow :=
    selectChipLanes ({ slotMode := .pinned, aggrColOps := 12000000 } : VectorizeConfig)
      demoCallableId narrowChip8 false (some 65536)
  let decNarrowAggrMid :=
    selectChipLanes ({ slotMode := .pinned, aggrColOps := 12000000 } : VectorizeConfig)
      demoCallableId narrowChip8 false (some 524288)
  let decNarrowAggrHigh :=
    selectChipLanes ({ slotMode := .pinned, aggrColOps := 12000000 } : VectorizeConfig)
      demoCallableId narrowChip8 false (some 2097152)
  n := n + (← check "VectorizePlan.aggrLow" (decNarrowAggrLow.chosenLanes == 1))
  n := n + (← check "VectorizePlan.aggrMid" (decNarrowAggrMid.chosenLanes == 2))
  n := n + (← check "VectorizePlan.aggrHigh" (decNarrowAggrHigh.chosenLanes == 4))
  -- 3. End-to-end `VectorizedPlan` build & memo round-trip
  let demoPlanRoundTrip : Bool :=
    match Grouping.preparePlan demoSystem demoId [] with
    | .error _ => false
    | .ok basePlan =>
        match buildAutoVectorizedPlan ({ slotMode := .pinned } : VectorizeConfig)
            basePlan ["wide34"] demoCallableId (fun _ => some 65536) with
        | .error _ => false
        | .ok (vplan, _) =>
            let emptyRom : WireROM GF := ⟨[]⟩
            let mkNarrowRow (a b : GF) : WeightedRow GF :=
              let t0 := a * b
              let t1 := t0 + a
              let t2 := t1 + b
              let t3 := t2 + 1
              ⟨⟨"narrow8", [a, b, t3, t0, t1, t2, t3, 1, 1]⟩, 1⟩
            let r0 := mkNarrowRow 2 3
            let r1 := mkNarrowRow 4 5
            let r2 := mkNarrowRow 6 7
            let r3 := mkNarrowRow 8 9
            let r4 := mkNarrowRow 10 11
            let wrows : List (WeightedRow GF) :=
              [r0, ⟨r1.row, 0⟩, ⟨r2.row, 0⟩, ⟨r3.row, 0⟩, ⟨r4.row, 0⟩]
            let root : Message GF :=
              ⟨"narrow8", [WireValue.field (2 : GF), WireValue.field (3 : GF)], WireValue.field (12 : GF)⟩
            let packed := vplan.packWeightedRowsFromBase wrows
            let lifted := vplan.liftWeightedRows packed
            let badDup := match VectorizedPlan.build basePlan [("narrow8", 4), ("narrow8", 2)] with
              | .error _ => true | .ok _ => false
            let badK1 := match VectorizedPlan.build basePlan [("narrow8", 1)] with
              | .error _ => true | .ok _ => false
            let badUnknown := match VectorizedPlan.build basePlan [("missing_chip", 4)] with
              | .error _ => true | .ok _ => false
            vplan.checkValid &&
            (vplan.lanesOf "narrow8" == 4) &&
            (vplan.lanesOf "capped22" == 2) &&
            (vplan.lanesOf "wide34" == 1) &&
            (basePlan.checkMemo emptyRom root wrows == .ok ()) &&
            (vplan.checkMemo emptyRom root packed == .ok ()) &&
            (basePlan.checkMemo emptyRom root lifted == .ok ()) &&
            (vecPlanPhysicalRowCount "narrow8" packed == 2) &&
            (vplan.weightedRowCount packed == 8) &&
            decide (lifted.length ≤ vplan.weightedRowCount packed) &&
            badDup && badK1 && badUnknown
  n := n + (← check "VectorizePlan.demoPlanRoundTrip" (demoPlanRoundTrip == true))
  -- 4. End-to-end `K = 8` `VectorizedPlan` round-trip
  let demoPlanK8RoundTrip : Bool :=
    match Grouping.preparePlan demoSystem demoId [] with
    | .error _ => false
    | .ok basePlan =>
        match VectorizedPlan.build basePlan [("narrow8", 8)] with
        | .error _ => false
        | .ok vplan =>
            let emptyRom : WireROM GF := ⟨[]⟩
            let mkNarrowRow (a b : GF) : WeightedRow GF :=
              let t0 := a * b
              let t1 := t0 + a
              let t2 := t1 + b
              let t3 := t2 + 1
              ⟨⟨"narrow8", [a, b, t3, t0, t1, t2, t3, 1, 1]⟩, 1⟩
            let r0 := mkNarrowRow 2 3
            let wrows : List (WeightedRow GF) :=
              r0 :: (List.range 7).map fun i =>
                ⟨(mkNarrowRow ((i + 3 : Nat) : GF) ((i + 4 : Nat) : GF)).row, 0⟩
            let root : Message GF :=
              ⟨"narrow8", [WireValue.field (2 : GF), WireValue.field (3 : GF)], WireValue.field (12 : GF)⟩
            let packed := vplan.packWeightedRowsFromBase wrows
            let lifted := vplan.liftWeightedRows packed
            vplan.checkValid &&
            (vplan.lanesOf "narrow8" == 8) &&
            (basePlan.checkMemo emptyRom root wrows == .ok ()) &&
            (vplan.checkMemo emptyRom root packed == .ok ()) &&
            (basePlan.checkMemo emptyRom root lifted == .ok ()) &&
            (vecPlanPhysicalRowCount "narrow8" packed == 1) &&
            (vplan.weightedRowCount packed == 8)
  n := n + (← check "VectorizePlan.demoPlanK8RoundTrip" (demoPlanK8RoundTrip == true))
  -- 5. Lane-factor cap (`K ≤ 16`)
  let demoPlanK16CapCheck : Bool :=
    match Grouping.preparePlan demoSystem demoId [] with
    | .error _ => false
    | .ok basePlan =>
        let ok16 := match VectorizedPlan.build basePlan [("narrow8", 16)] with
          | .ok vplan => vplan.checkValid && (vplan.lanesOf "narrow8" == 16)
          | .error _ => false
        let rejectBuild17 := match VectorizedPlan.build basePlan [("narrow8", 17)] with
          | .error _ => true
          | .ok _ => false
        let crafted17 : VectorizedPlan demoSystem demoId :=
          { base := basePlan
            entries := [{ orig := narrowChip8, lanes := 17 }] }
        let rejectCheck17 := !crafted17.checkValid
        ok16 && rejectBuild17 && rejectCheck17
  n := n + (← check "VectorizePlan.demoPlanK16CapCheck" (demoPlanK16CapCheck == true))
  n := n + (← check "VectorizePlan.maxVectorizedLanes" (maxVectorizedLanes == 16))
  return n

end VectorizePlan

/-! ## 8. `Aiur.Tiling.Enables` (24 checks) -/

namespace Enables

open Aiur.Circuit Aiur.Optimized Aiur.Tiling.Bridge

private local instance : Fact (Nat.Prime 97) := ⟨by decide⟩
private local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private def testChip (F : Type) [Field F] [DecidableEq F] (n : Nat)
    (cs : List (ArithExpr F)) (enables : List (ArithExpr F)) : Chip F :=
  { name := "test"
    numVars := n
    inputs := []
    output := .tuple []
    constraints := cs
    sends := enables.map fun e => ⟨"callee", [], .tuple [], e⟩
    memory := [] }

private def mkBool (F : Type) [Field F] (v : Var) : ArithExpr F :=
  .mul (.var v) (.sub (.var v) (.const 1))

private def mkSum (F : Type) [Field F] (vs : List Var) : ArithExpr F :=
  vs.foldl (fun acc v => .add acc (.var v)) (.const 0)

def run : IO Nat := do
  let mut n := 0
  -- Positive controls
  n := n + (← check "Enables.pos_var" (checkChipEnables (testChip (ZMod 97) 3 [mkBool (ZMod 97) 0] [.var 0]) == true))
  n := n + (← check "Enables.pos_comp" (checkChipEnables (testChip (ZMod 97) 3 [mkBool (ZMod 97) 0] [.sub (.const 1) (.var 0)]) == true))
  n := n + (← check "Enables.pos_prod" (checkChipEnables (testChip (ZMod 97) 3
    [mkBool (ZMod 97) 0, mkBool (ZMod 97) 1] [.mul (.var 0) (.var 1)]) == true))
  n := n + (← check "Enables.pos_mutex_pair" (checkChipEnables (testChip (ZMod 97) 3
    [mkBool (ZMod 97) 0, mkBool (ZMod 97) 1, .mul (.var 0) (.var 1)]
    [.add (.var 0) (.var 1)]) == true))
  -- 20-variable pairwise mutually exclusive sum
  n := n + (← check "Enables.clique_20" (checkChipEnables (testChip (ZMod 97) 21
    ((List.range 20).map (mkBool (ZMod 97)) ++
      (List.range 20).flatMap fun i =>
        (List.range i).map fun j => .mul (.var i) (.var j))
    [mkSum (ZMod 97) (List.range 20)]) == true))
  -- 15-variable forced-zero sum S*(S + 1) = 0
  n := n + (← check "Enables.forced_zero_15_pos" (checkChipEnables (testChip (ZMod 97) 16
    ((List.range 15).map (mkBool (ZMod 97)) ++
      [.mul (mkSum (ZMod 97) (List.range 15))
        (.add (mkSum (ZMod 97) (List.range 15)) (.const 1))])
    [.add (.var 0) (.var 1)]) == true))
  n := n + (← check "Enables.forced_zero_15_neg" (checkChipEnables (testChip (ZMod 97) 16
    ((List.range 15).map (mkBool (ZMod 97)))
    [.add (.var 0) (.var 1)]) == false))
  -- Small-characteristic soundness in ZMod 5
  n := n + (← check "Enables.small_char_zmod5" (checkChipEnables (testChip (ZMod 5) 5
    ((List.range 4).map (mkBool (ZMod 5)) ++
      [.mul (mkSum (ZMod 5) (List.range 4))
        (.add (mkSum (ZMod 5) (List.range 4)) (.const 1))])
    [.add (.var 0) (.var 1)]) == false))
  -- Nested match-arm bridge
  n := n + (← check "Enables.nested_match_arm" (checkChipEnables (testChip (ZMod 97) 6
    ((List.range 6).map (mkBool (ZMod 97)) ++
      [.sub (.add (.var 0) (.var 1)) (.var 4),
       .sub (.add (.var 2) (.var 3)) (.var 5),
       .mul (.var 4) (.var 5)])
    [.add (.var 0) (.var 2)]) == true))
  -- Propagated substituted choice arms & alternating signs
  n := n + (← check "Enables.substituted_choice_arms" (checkChipEnables (testChip (ZMod 97) 6
    ((List.range 6).map (mkBool (ZMod 97)) ++
      [.mul (.sub (.sub (.var 0) (.var 1)) (.var 2))
            (.sub (.sub (.sub (.var 0) (.var 1)) (.var 2)) (.const 1)),
       .mul (.sub (.var 1) (.var 3)) (.sub (.sub (.var 1) (.var 3)) (.const 1)),
       .mul (.var 0) (.var 4),
       .mul (.sub (.var 4) (.var 5)) (.sub (.sub (.var 4) (.var 5)) (.const 1))])
    [.sub (.sub (.var 0) (.var 1)) (.var 2),
     .add (.sub (.var 0) (.var 1)) (.var 3),
     .add (.sub (.var 0) (.var 1)) (.sub (.var 4) (.var 5))]) == true))
  -- Small-characteristic soundness on semi-uniform product
  n := n + (← check "Enables.semi_uniform_zmod5" (checkChipEnables (testChip (ZMod 5) 5
    ((List.range 5).map (mkBool (ZMod 5)) ++
      [.mul (.sub (.var 4) (mkSum (ZMod 5) (List.range 4)))
            (.sub (.sub (.var 4) (mkSum (ZMod 5) (List.range 4))) (.const 1))])
    [.sub (.var 4) (.var 0)]) == false))
  -- Complementary-guard non-univariate boolean variable
  n := n + (← check "Enables.complementary_guard" (checkChipEnables (testChip (ZMod 97) 3
    [.mul (.sub (.const 1) (.add (.var 0) (.var 1))) (.var 2),
     .mul (.add (.var 0) (.var 1)) (.sub (.var 2) (.const 1))]
    [.var 2, .sub (.const 1) (.var 2)]) == true))
  -- Telescoping cascade + Form A mixed-sign exclusion
  n := n + (← check "Enables.telescoping_formA" (checkChipEnables (testChip (ZMod 97) 8
    ([mkBool (ZMod 97) 3, mkBool (ZMod 97) 4, mkBool (ZMod 97) 5, mkBool (ZMod 97) 6, mkBool (ZMod 97) 7,
      .mul (.var 2) (.sub (.sub (.const 1) (.var 2)) (.var 3)),
      .mul (.var 1) (.sub (.sub (.sub (.const 1) (.var 1)) (.var 2)) (.var 3)),
      .mul (.add (.var 4) (.var 5))
        (.add (.add (.sub (.const 1) (.add (.add (.var 1) (.var 2)) (.var 3))) (.var 6)) (.var 7))])
    [.add (.add (.var 1) (.var 2)) (.var 3),
     .add (.var 4) (.var 6)]) == true))
  -- Form B mixed-sign exclusion
  n := n + (← check "Enables.formB_mixed_sign" (checkChipEnables (testChip (ZMod 97) 5
    ((List.range 5).map (mkBool (ZMod 97)) ++
      [.mul (.add (.var 1) (.var 2))
        (.sub (.var 0) (.add (.add (.add (.var 1) (.var 2)) (.var 3)) (.var 4)))])
    [.add (.var 1) (.var 3),
     .sub (.sub (.var 0) (.var 1)) (.var 2)]) == true))
  -- Prefix-zero chain with non-boolean intermediate arm
  n := n + (← check "Enables.prefix_zero_chain" (checkChipEnables (testChip (ZMod 97) 8
    (let p0 : ArithExpr (ZMod 97) := .sub (.const 1) (mkSum (ZMod 97) [0, 1, 2, 3, 6, 7])
     let b1 : ArithExpr (ZMod 97) := .var 0
     let b2 : ArithExpr (ZMod 97) := .var 1
     let b3 : ArithExpr (ZMod 97) := .add (.var 4) (.var 5)
     let b4 : ArithExpr (ZMod 97) := .sub (.add (.var 2) (.var 3)) (.add (.var 4) (.var 5))
     let b5 : ArithExpr (ZMod 97) := .add (.var 6) (.var 7)
     let p1 : ArithExpr (ZMod 97) := .add p0 b1
     let p2 : ArithExpr (ZMod 97) := .add p1 b2
     let p3 : ArithExpr (ZMod 97) := .add p2 b3
     let p4 : ArithExpr (ZMod 97) := .add p3 b4
     [mkBool (ZMod 97) 0, mkBool (ZMod 97) 2, mkBool (ZMod 97) 3,
      mkBool (ZMod 97) 4, mkBool (ZMod 97) 5, mkBool (ZMod 97) 6, mkBool (ZMod 97) 7,
      .mul b1 p0, .mul b2 p1, .mul b3 p2, .mul b4 p3, .mul b5 p4])
    [.var 1, mkSum (ZMod 97) [0, 1, 4, 5, 6, 7]]) == true))
  -- Clique substitution + multi-parent `sumDiff` + disjoint `groupClique`
  n := n + (← check "Enables.clique_subst_sumDiff" (checkChipEnables (testChip (ZMod 97) 9
    ((List.range 9).map (mkBool (ZMod 97)) ++
      [let c : ArithExpr (ZMod 97) := mkSum (ZMod 97) [0, 1, 2, 3]
       .mul c (.sub c (.const 1)),
       let d : ArithExpr (ZMod 97) := .sub (.add (.var 0) (.var 1)) (mkSum (ZMod 97) [4, 5, 6])
       .mul d (.sub d (.const 1)),
       .mul (.var 7) (.sub (.add (.var 2) (.var 3)) (.var 7)),
       .mul (.var 8) (.sub (.var 4) (.var 8))])
    [mkSum (ZMod 97) [4, 2, 3],
     .sub (mkSum (ZMod 97) [4, 2, 3]) (.var 7),
     .sub (.sub (mkSum (ZMod 97) [4, 2, 3]) (.var 7)) (.var 8)]) == true))
  -- 2-hop transitive `multiImpl` + lifted `groupClique`
  n := n + (← check "Enables.two_hop_multiImpl" (checkChipEnables (testChip (ZMod 97) 7
    ((List.range 7).map (mkBool (ZMod 97)) ++
      [.mul (.var 0) (.var 1),
       let d1 : ArithExpr (ZMod 97) := .sub (.add (.var 0) (.var 1)) (mkSum (ZMod 97) [2, 3, 6])
       .mul d1 (.sub d1 (.const 1)),
       let d2 : ArithExpr (ZMod 97) := .sub (.add (.var 2) (.var 3)) (mkSum (ZMod 97) [4, 5])
       .mul d2 (.sub d2 (.const 1))])
    [.sub (.add (.var 0) (.var 1)) (mkSum (ZMod 97) [4, 5, 6])]) == true))
  -- 8-hop diamond `multiImpl` chain
  n := n + (← check "Enables.eight_hop_diamond" (checkChipEnables (testChip (ZMod 97) 18
    ((List.range 18).map (mkBool (ZMod 97)) ++
      [let d0 : ArithExpr (ZMod 97) := .sub (.var 0) (mkSum (ZMod 97) [1, 2])
       .mul d0 (.sub d0 (.const 1)),
       let d1 : ArithExpr (ZMod 97) := .sub (mkSum (ZMod 97) [1, 2]) (mkSum (ZMod 97) [3, 4])
       .mul d1 (.sub d1 (.const 1)),
       let d2 : ArithExpr (ZMod 97) := .sub (mkSum (ZMod 97) [3, 4]) (mkSum (ZMod 97) [5, 6])
       .mul d2 (.sub d2 (.const 1)),
       let d3 : ArithExpr (ZMod 97) := .sub (mkSum (ZMod 97) [5, 6]) (mkSum (ZMod 97) [7, 8])
       .mul d3 (.sub d3 (.const 1)),
       let d4 : ArithExpr (ZMod 97) := .sub (mkSum (ZMod 97) [7, 8]) (mkSum (ZMod 97) [9, 10])
       .mul d4 (.sub d4 (.const 1)),
       let d5 : ArithExpr (ZMod 97) := .sub (mkSum (ZMod 97) [9, 10]) (mkSum (ZMod 97) [11, 12])
       .mul d5 (.sub d5 (.const 1)),
       let d6 : ArithExpr (ZMod 97) := .sub (mkSum (ZMod 97) [11, 12]) (mkSum (ZMod 97) [13, 14])
       .mul d6 (.sub d6 (.const 1)),
       let d7 : ArithExpr (ZMod 97) := .sub (mkSum (ZMod 97) [13, 14]) (mkSum (ZMod 97) [15, 16])
       .mul d7 (.sub d7 (.const 1)),
       .mul (.var 17) (.sub (.var 16) (.var 17))])
    [.add (.sub (.const 1) (.var 0)) (.var 16),
     .sub (.var 0) (.var 16),
     .add (.sub (.var 0) (.var 16)) (.var 17)]) == true))
  -- Multi-hop disjoint 2-var fan-in exclusion
  n := n + (← check "Enables.multi_hop_fanin" (checkChipEnables (testChip (ZMod 97) 18
    ((List.range 18).map (mkBool (ZMod 97)) ++
      [let top : ArithExpr (ZMod 97) := mkSum (ZMod 97) [0, 1, 2, 3, 4, 5]
       .mul top (.sub top (.const 1)),
       let a1 : ArithExpr (ZMod 97) := .sub (mkSum (ZMod 97) [0, 1]) (mkSum (ZMod 97) [6, 7])
       .mul a1 (.sub a1 (.const 1)),
       let a2 : ArithExpr (ZMod 97) := .sub (mkSum (ZMod 97) [6, 7]) (mkSum (ZMod 97) [12, 13])
       .mul a2 (.sub a2 (.const 1)),
       let b1 : ArithExpr (ZMod 97) := .sub (mkSum (ZMod 97) [2, 3]) (mkSum (ZMod 97) [8, 9])
       .mul b1 (.sub b1 (.const 1)),
       let b2 : ArithExpr (ZMod 97) := .sub (mkSum (ZMod 97) [8, 9]) (mkSum (ZMod 97) [14, 15])
       .mul b2 (.sub b2 (.const 1)),
       let c1 : ArithExpr (ZMod 97) := .sub (mkSum (ZMod 97) [4, 5]) (mkSum (ZMod 97) [10, 11])
       .mul c1 (.sub c1 (.const 1)),
       let c2 : ArithExpr (ZMod 97) := .sub (mkSum (ZMod 97) [10, 11]) (mkSum (ZMod 97) [16, 17])
       .mul c2 (.sub c2 (.const 1))])
    [mkSum (ZMod 97) [12, 13, 14, 15, 16, 17]]) == true))
  -- Dead-branch `S * (-S) = 0` forced-zero propagation down `multiImpl`
  n := n + (← check "Enables.dead_branch_forced_zero" (checkChipEnables (testChip (ZMod 97) 9
    ((List.range 9).map (mkBool (ZMod 97)) ++
      [let s : ArithExpr (ZMod 97) := mkSum (ZMod 97) [0, 1, 2]
       .mul s (.sub (.const 0) s),
       let d : ArithExpr (ZMod 97) := .sub (.add (.var 1) (.var 2)) (.add (.var 3) (.var 4))
       .mul d (.sub d (.const 1)),
       let c : ArithExpr (ZMod 97) := mkSum (ZMod 97) [5, 6, 7, 8]
       .mul c (.sub c (.const 1))])
    [mkSum (ZMod 97) [3, 4, 5, 6, 7, 8]]) == true))
  -- Negative controls
  n := n + (← check "Enables.neg_unconstrained" (checkChipEnables (testChip (ZMod 97) 2 [] [.var 0]) == false))
  n := n + (← check "Enables.neg_doubled" (checkChipEnables (testChip (ZMod 97) 2 [mkBool (ZMod 97) 0] [.add (.var 0) (.var 0)]) == false))
  n := n + (← check "Enables.neg_negated" (checkChipEnables (testChip (ZMod 97) 2 [mkBool (ZMod 97) 0] [.sub (.const 0) (.var 0)]) == false))
  n := n + (← check "Enables.neg_non_exclusive" (checkChipEnables (testChip (ZMod 97) 3
    [mkBool (ZMod 97) 0, mkBool (ZMod 97) 1] [.add (.var 0) (.var 1)]) == false))
  return n

end Enables

/-! ## 9. `Aiur.Tiling.VectorRom` (12 checks) -/

namespace VectorRom

open Aiur Aiur.Tiling Aiur.Tiling.WideStage Aiur.Tiling.Bridge Aiur.Tiling.VectorRom

private abbrev SmokeGF := ZMod Aiur.Library.U32.Goldilocks.modulus

private def evalAirLookups (a : Air SmokeGF) (main : Nat → Scalar.Circuit.Var → SmokeGF) :
    List (List SmokeGF × SmokeGF) :=
  (List.range a.rows).flatMap fun r =>
    let env := a.assign main r
    a.circuit.lookups.map fun lk =>
      (lk.args.map (·.denote env), lk.multiplicity.denote env)

private def smokeScalarMain : Nat → Scalar.Circuit.Var → SmokeGF := fun i v =>
  match v with
  | 0 => ((i + 1 : Nat) : SmokeGF)
  | 1 => ((100 + i : Nat) : SmokeGF)
  | 2 => ((200 + 3 * i : Nat) : SmokeGF)
  | 3 => ((300 + 7 * i : Nat) : SmokeGF)
  | _ => 0

def run : IO Nat := do
  let mut n := 0
  n := n + (← check "VectorRom.rows_16" ((vectorRomAir (F := SmokeGF) 3 4 16).rows == 4))
  n := n + (← check "VectorRom.width_16" ((vectorRomAir (F := SmokeGF) 3 4 16).circuit.width == 16))
  n := n + (← check "VectorRom.fixedWidth_16" ((vectorRomAir (F := SmokeGF) 3 4 16).circuit.fixedWidth == 1))
  n := n + (← check "VectorRom.constraints_empty" ((vectorRomAir (F := SmokeGF) 3 4 16).circuit.constraints.isEmpty == true))
  n := n + (← check "VectorRom.lookups_len" ((vectorRomAir (F := SmokeGF) 3 4 16).circuit.lookups.length == 4))
  n := n + (← check "VectorRom.inBounds" (SingleCircuit.Circuit.inBounds (vectorRomAir (F := SmokeGF) 3 4 16).circuit == true))
  n := n + (← check "VectorRom.rows_17" ((vectorRomAir (F := SmokeGF) 3 4 17).rows == 5))
  n := n + (← check "VectorRom.rows_1024_k4" ((vectorRomAir (F := SmokeGF) 3 4 1024).rows == 256))
  n := n + (← check "VectorRom.rows_1024_k8" ((vectorRomAir (F := SmokeGF) 3 8 1024).rows == 128))
  n := n + (← check "VectorRom.fixed_col" ((List.range 4).map (fun r => vectorRomFixed (F := SmokeGF) 4 r 0) == [0, 4, 8, 12]))
  n := n + (← check "VectorRom.lookup_eq" (evalAirLookups (vectorRomAir (F := SmokeGF) 3 4 16)
      (packVectorRomMain 3 4 smokeScalarMain) ==
    evalAirLookups (romAir (F := SmokeGF) 3 16) smokeScalarMain))
  n := n + (← check "VectorRom.pack_unpack_roundtrip" ((List.range 16).all fun i =>
    (List.range 4).all fun v =>
      unpackVectorRomMain 3 4 (packVectorRomMain 3 4 smokeScalarMain) i v == smokeScalarMain i v))
  return n

end VectorRom

/-! ## 10. `Aiur.Trace.Export` (12 checks) -/

namespace TraceExport

open Aiur Aiur.Trace

def run : IO Nat := do
  let mut n := 0
  n := n + (← check "TraceExport.distinct_true" (allDistinctNames ["f", "g", "map0"] == true))
  n := n + (← check "TraceExport.distinct_false_1" (allDistinctNames ["f", "g", "f"] == false))
  n := n + (← check "TraceExport.distinct_false_2" (allDistinctNames ["chipA", "chipB", "chipA"] == false))
  n := n + (← check "TraceExport.memWidths_ok" (allMemWidthsBelowModulus (F := Nat) 4
    [{ name := "ok", inputs := [], output := ⟨.field, []⟩, numVars := 2,
       constraints := [], sends := [],
       memory := [⟨.const 0, ⟨.tuple [.field, .field], [.var 0, .var 1]⟩, .const 1⟩] }] == true))
  n := n + (← check "TraceExport.memWidths_fail" (allMemWidthsBelowModulus (F := Nat) 2
    [{ name := "tooWide", inputs := [], output := ⟨.field, []⟩, numVars := 2,
       constraints := [], sends := [],
       memory := [⟨.const 0, ⟨.tuple [.field, .field], [.var 0, .var 1]⟩, .const 1⟩] }] == false))
  n := n + (← check "TraceExport.planVersion" (planVersion == 3))
  n := n + (← check "TraceExport.planVersionVectorized" (planVersionVectorized == 4))
  n := n + (← check "TraceExport.vectorizationMagic_size" (Artifact.vectorizationMagic.size == 8))
  n := n + (← check "TraceExport.vec_roundtrip" ((encodeVectorizationEntries [("chipA", 4), ("chipB", 2)] >>= decodeVectorization) ==
    .ok [("chipA", 4), ("chipB", 2)]))
  n := n + (← check "TraceExport.vec_roundtrip_empty" ((encodeVectorizationEntries [] >>= decodeVectorization) == .ok []))
  n := n + (← check "TraceExport.vec_bad_magic" ((match decodeVectorization "IXAIURG\x00".toUTF8 with | .error _ => true | .ok _ => false) == true))
  n := n + (← check "TraceExport.vec_trailing_byte" ((match encodeVectorizationEntries [("chipA", 4)] with
    | .ok bs => (match decodeVectorization (bs.push 0) with | .error _ => true | .ok _ => false)
    | .error _ => false) == true))
  return n

end TraceExport

/-! ## 11. `Aiur.Trace.ExportCodec` (28 checks) -/

namespace ExportCodec

open Aiur Aiur.Ixon Aiur.Circuit Aiur.Optimized Aiur.Execution Aiur.Execution.Codec
open Aiur.Tiling.Ixa Aiur.Trace Aiur.Trace.ExportCodec

private abbrev TestF := Library.U32.Goldilocks.F
private abbrev testMod : Nat := Library.U32.Goldilocks.modulus

private def sampleChip : Chip TestF where
  name := "demo_chip"
  inputs := [⟨.field, [0]⟩, ⟨.field, [1]⟩]
  output := ⟨.field, [.add (.var 0) (.var 1)]⟩
  numVars := 3
  constraints := [.sub (.var 2) (.mul (.var 0) (.var 1))]
  sends := [⟨"callee", [⟨.field, [.var 0]⟩], ⟨.field, [2]⟩, .const 1⟩]
  memory := [⟨.var 0, ⟨.tuple [.field, .field], [.var 1, .var 2]⟩, .const 1⟩]

private def sampleDepthCfg : Depth.Config where
  limbs := [16, 8]
  ranks := [("demo_chip", 2)]
  plans := [("demo_chip", { recursive := true, slots := [.plain, .exact, .gap, .external] })]

private def sampleGroupLayout : Grouping.Layout TestF where
  name := "demo_group"
  width := 5
  members := [⟨"demo_chip", #[0, 1, 2, 3], 4, [(1, .add (.var 0) (.const 7))], [], sampleChip, [], #[]⟩]
  receive := [.const 1, .var 0]
  sends := [⟨.var 4, [.const 2, .var 1]⟩]

def run : IO Nat := do
  let mut n := 0
  -- Primitive U8 / U32 / U64 / String / List / Field round-trips
  n := n + (← check "ExportCodec.u8_0" ((Ixon.run (putU8 0) >>= Reader.runExact getU8) == .ok 0))
  n := n + (← check "ExportCodec.u8_255" ((Ixon.run (putU8 255) >>= Reader.runExact getU8) == .ok 255))
  n := n + (← check "ExportCodec.u32_0" ((Ixon.run (putU32 0) >>= Reader.runExact getU32) == .ok 0))
  n := n + (← check "ExportCodec.u32_127" ((Ixon.run (putU32 127) >>= Reader.runExact getU32) == .ok 127))
  n := n + (← check "ExportCodec.u32_128" ((Ixon.run (putU32 128) >>= Reader.runExact getU32) == .ok 128))
  n := n + (← check "ExportCodec.u32_16512" ((Ixon.run (putU32 16512) >>= Reader.runExact getU32) == .ok 16512))
  n := n + (← check "ExportCodec.u32_82048" ((Ixon.run (putU32 82048) >>= Reader.runExact getU32) == .ok 82048))
  n := n + (← check "ExportCodec.u32_16859264" ((Ixon.run (putU32 16859264) >>= Reader.runExact getU32) == .ok 16859264))
  n := n + (← check "ExportCodec.u32_max" ((Ixon.run (putU32 0xFFFFFFFF) >>= Reader.runExact getU32) == .ok 0xFFFFFFFF))
  n := n + (← check "ExportCodec.u64_0" ((Ixon.run (putU64 0) >>= Reader.runExact getU64) == .ok 0))
  n := n + (← check "ExportCodec.u64_mid" ((Ixon.run (putU64 4311826560) >>= Reader.runExact getU64) == .ok 4311826560))
  n := n + (← check "ExportCodec.u64_goldilocks" ((Ixon.run (putU64 0xFFFFFFFF00000001) >>= Reader.runExact getU64) == .ok 0xFFFFFFFF00000001))
  n := n + (← check "ExportCodec.u64_max" ((Ixon.run (putU64 0xFFFFFFFFFFFFFFFF) >>= Reader.runExact getU64) == .ok 0xFFFFFFFFFFFFFFFF))
  n := n + (← check "ExportCodec.string_empty" ((Ixon.run (putString "") >>= Reader.runExact getString) == .ok ""))
  n := n + (← check "ExportCodec.string_name" ((Ixon.run (putString "ixvm_step") >>= Reader.runExact getString) == .ok "ixvm_step"))
  n := n + (← check "ExportCodec.list_nat" ((Ixon.run (putList [1, 128, 65536] Ixon.nat) >>= Reader.runExact (getList getNat)) ==
    .ok [1, 128, 65536]))
  n := n + (← check "ExportCodec.field_narrow" ((Ixon.run (putField .narrow testMod 42) >>= Reader.runExact (getField .narrow testMod)) == .ok 42))
  n := n + (← check "ExportCodec.field_wide" ((Ixon.run (putField .wide testMod 42) >>= Reader.runExact (getField .wide testMod)) == .ok 42))
  -- Vectorized entry & header round-trips
  n := n + (← check "ExportCodec.vec_entry_4" ((Ixon.run (putVectorizedEntry "narrow8" 4) >>= Reader.runExact decodeVecEntry) ==
    .ok ("narrow8", 4)))
  n := n + (← check "ExportCodec.vec_entry_16" ((Ixon.run (putVectorizedEntry "chip16" 16) >>= Reader.runExact decodeVecEntry) ==
    .ok ("chip16", 16)))
  n := n + (← check "ExportCodec.header_v3" ((Ixon.run (putTraceHeader .narrow planVersion testMod [16, 8]) >>=
      Reader.runExact (decodeTraceHeader .narrow)) ==
    .ok { version := 3, wide := false, modulus := testMod, limbs := [16, 8] }))
  n := n + (← check "ExportCodec.header_v4" ((Ixon.run (putTraceHeader .wide planVersionVectorized testMod [16, 8]) >>=
      Reader.runExact (decodeTraceHeader .wide)) ==
    .ok { version := 4, wide := true, modulus := testMod, limbs := [16, 8] }))
  -- Depth metadata round-trip
  n := n + (← check "ExportCodec.depth_roundtrip" ((match Ixon.run (putDepth sampleDepthCfg sampleChip) >>= Reader.runExact decodeDepth with
    | .ok d =>
        let exp := IDepth.of sampleDepthCfg sampleChip
        d.column == exp.column && d.rank == exp.rank && d.slots == exp.slots
    | .error _ => false) == true))
  -- Concrete chip round-trip (narrow & wide node-pooled)
  n := n + (← check "ExportCodec.chip_narrow" ((match Ixon.run (withNodesWithEncoding .narrow (putChip ZMod.val sampleChip) (some testMod)) >>=
      Reader.runExact (decodeStandaloneChip (F := TestF) .narrow testMod) with
    | .ok c =>
        let exp := IChip.ofChip sampleChip
        c.name == exp.name && c.width == exp.width && c.activation == exp.activation &&
        c.inputs == exp.inputs && c.output == exp.output && c.constraints == exp.constraints &&
        c.sends.length == exp.sends.length && c.memory.length == exp.memory.length
    | .error _ => false) == true))
  n := n + (← check "ExportCodec.chip_wide" ((match Ixon.run (withNodesWithEncoding .wide (putChip ZMod.val sampleChip) (some testMod)) >>=
      Reader.runExact (decodeStandaloneChip (F := TestF) .wide testMod) with
    | .ok c =>
        let exp := IChip.ofChip sampleChip
        c.name == exp.name && c.width == exp.width && c.activation == exp.activation &&
        c.inputs == exp.inputs && c.output == exp.output && c.constraints == exp.constraints
    | .error _ => false) == true))
  -- Concrete group layout round-trip
  n := n + (← check "ExportCodec.group_narrow" ((match Ixon.run (withNodesWithEncoding .narrow (putGroup ZMod.val sampleGroupLayout) (some testMod)) >>=
      Reader.runExact (decodeGroup (F := TestF) .narrow testMod) with
    | .ok g =>
        let exp := IGroup.ofLayout sampleGroupLayout
        g.name == exp.name && g.width == exp.width && g.activation == exp.activation &&
        g.constraints == exp.constraints && g.receive == exp.receive &&
        g.sends.length == exp.sends.length && g.members.length == exp.members.length
    | .error _ => false) == true))
  -- Negative controls
  n := n + (← check "ExportCodec.neg_trailing_byte" ((match Ixon.run (putU32 42) with
    | .ok bs => (Reader.runExact getU32 (bs.push 0)).isOk == false
    | .error _ => false) == true))
  n := n + (← check "ExportCodec.neg_bad_version" ((match Ixon.run (putTraceHeader .narrow 99 testMod []) with
    | .ok bs => (Reader.runExact (decodeTraceHeader .narrow) bs).isOk == false
    | .error _ => false) == true))
  return n

end ExportCodec

def run : IO Unit := do
  let mut total := 0
  total := total + (← CleanRoom.run)
  total := total + (← MultiStarkSpec.run)
  total := total + (← DegreeBudget.run)
  total := total + (← ExactCompleteness.run)
  total := total + (← Split.run)
  total := total + (← Vectorize.run)
  total := total + (← VectorizePlan.run)
  total := total + (← Enables.run)
  total := total + (← VectorRom.run)
  total := total + (← TraceExport.run)
  total := total + (← ExportCodec.run)
  IO.println s!"Passed {total} migrated production guard checks."

end AiurProdGuardTests
