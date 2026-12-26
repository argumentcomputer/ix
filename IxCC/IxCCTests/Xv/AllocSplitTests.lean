import IxCC.Xv.Alloc.Driver
import IxCC.Lir.SplitEdges
import IxCCTests.Xv.Support
import IxCCTests.Xv.Diff
import IxCCTests.Lir.Kernels
import IxCCTests.Lir.Gen
import IxCCTests.GuardRunner

/-!
# Live-range splitting & rematerialization tests for `Xv.Alloc.GraphColor`

Tests high-pressure register allocation kernels comparing `GraphColor.run`
(loop/call-boundary live-range splitting + constant/`lea` rematerialization
spill-cost modeling) against `GraphColor.runBaseline`:

1. **Cross-call loop invariants (`loopCrossCallInvariants`)**: 8 values live
   across calls both before and after a call-free hot loop. Splitting promotes
   spilled loop-used values into free caller-saved registers inside the loop
   while preserving clean home slots, eliminating all loop-body reloads/spills
   and avoiding re-stores before the post-loop call.
2. **Conditional call inside a hot loop (`loopConditionalCall`)**: a loop with
   a non-cold conditional call branch and 9 live loop variables (including
   loop-carried accumulators). Splitting keeps all hot-path variables in
   registers on the call-free fast path while spilling/reloading only on the
   conditional call branch.
3. **18 live constants/`lea`s + hot loop accumulators (`highPressureConstantsLoop`)**:
   18 simultaneously live values (12 cheap `.any`-foldable constants/`lea`s +
   6 hot `.reg`-requiring / loop-carried variables) exceeding `K = 13`.
   Rematerialization-aware spill weights prioritize spilling cheap `.any`-foldable
   constants first, eliminating loop-body reload/spill traffic.
4. **Pre-call `.any`-def constants (`preCallAnyDefConstants`)**: `.any`-writable
   constants defined before a call and used afterwards with `.reg` uses are
   defined directly into their home slots (`mov [slot], imm`), cutting spill moves.
5. **Nested loop splitting (`nestedLoopSplit`)**: outer loop with a call
   wrapping a call-free inner loop sharing 8 live values; innermost-first
   promotion eliminates all inner-loop reloads and spills.
6. **Diamond call + call-free join (`diamondJoinSplit`)**: conditional call
   merging into a call-free join block with heavy `.reg` uses of 8 live values.
7. **Non-regression & randomized differential fuzzing**: all 8 standard Lir
   kernels (`fib`, `sumLoop`, `sumFrom`, `gcd`, `natAdd`, `natSub`, `natDiv`,
   `natMod`) at exact clocks plus 30 generated Lir programs (deterministic and
   chaos allocations) validate 100% and match `Xv.eval == Xl.eval`.
-/

set_option compiler.extract_closed false

namespace IxCCTests.Xv.AllocSplitTests

open IxCC IxCC.Lir IxCC.Xv IxCC.Xv.Alloc IxCCTests.Lir IxCCTests.Xv IxCCTests.Support

private def addRM : X86.Op := Select.row .add .w64 .RM
private def addMR : X86.Op := Select.row .add .w64 .MR
private def xorRM : X86.Op := Select.row .xor .w64 .RM
private def addMI8 : X86.Op := Select.row .add .w64 .MI8
private def subMI8 : X86.Op := Select.row .sub .w64 .MI8
private def cmpMI8 : X86.Op := Select.row .cmp .w64 .MI8
private def testMI : X86.Op := Select.row .test .w64 .MI
private def movMI64 : X86.Op := Select.row .mov .w64 .MI
private def movOI32 : X86.Op := Select.row .mov .w32 .OI
private def leaRM : X86.Op := Select.row .lea .w64 .RM

/-- Helper callee: `helper(x) = x + 3`. -/
private def helperFunc : Func VReg :=
  { name := "helper", params := [0], results := 1, blocks := #[
      { body := #[.op addMI8 [1] [.r 0, .i 3]], term := .ret [1] }
    ] }

/-- Edit counts restricted to a specific subset of block indices (e.g. loop blocks). -/
private def blockEdits (o : Output) (bs : List Label) : EditCounts :=
  bs.foldl (fun acc b =>
    match o.blocks[b]? with
    | some bo => bo.edits.foldl (fun c (_, e) => c.add e.counts) acc
    | none => acc) {}

/-- Total stack loads + stores (spills + reloads) in an `EditCounts`. -/
private def stackTraffic (c : EditCounts) : Nat := c.spills + c.reloads

/-- Compare `Xv.eval` against `Xl.eval` across full-digest and small clocks. -/
private def checkDiff (q : VProgram) (g : LProgram) (env : Xl.Env)
    (args : List Word) (seed : UInt64) : Except String Unit := do
  let mem := Region.initial seed
  let xvBig := digest (Xv.eval q 200 args mem Region.ctx)
  if xvBig == .stuck then return ()
  let xlBig := digest (Xl.eval g env 200 args mem Region.ctx)
  unless xvBig == xlBig do
    throw s!"at clock 200: Xv={xvBig.text}, Xl={xlBig.text}"
  for k in [(seed % 4).toNat, 24] do
    let a := light (Xv.eval q k args mem Region.ctx)
    let b := light (Xl.eval g env k args mem Region.ctx)
    unless a == b do throw s!"at clock {k}: Xv={a.text}, Xl={b.text}"

/-- Run both `GraphColor.run` (P10) and `GraphColor.runBaseline` on `mainFunc`
(calling `helperFunc` at index 1), validate both with `Validate.func`, verify
`Xv.eval == Xl.eval` on every input, and return `(p10Out, baseOut)`. -/
private def checkAndCompare (mainFunc : Func VReg) (inputs : List (List Word))
    (env : Xl.Env := {}) : Except String (Output × Output) := do
  let prog : VProgram := { funcs := #[mainFunc, helperFunc], main := 0 }
  let p10Main ← GraphColor.run env mainFunc
  let p10Help ← GraphColor.run env helperFunc
  let baseMain ← GraphColor.runBaseline env mainFunc
  let baseHelp ← GraphColor.runBaseline env helperFunc
  if let .error e := Validate.func env 0 mainFunc p10Main then
    throw s!"P10 rejected by validator: {e.text}"
  if let .error e := Validate.func env 0 mainFunc baseMain then
    throw s!"baseline rejected by validator: {e.text}"
  let xlP10 ← Validate.run env prog [p10Main, p10Help]
  let xlBase ← Validate.run env prog [baseMain, baseHelp]
  for args in inputs do
    checkDiff prog xlP10 env args 0
    checkDiff prog xlBase env args 0
  return (p10Main, baseMain)

/-! ## Kernel 1: Cross-call loop invariants (calls before & after a call-free loop) -/

private def loopCrossCallInvariants : Func VReg :=
  let b0 : Block VReg := {
    body := #[
      .op leaRM [2] [.m { base := some (.r 1), disp := 8 }],
      .op leaRM [3] [.m { base := some (.r 1), disp := 16 }],
      .op leaRM [4] [.m { base := some (.r 1), disp := 24 }],
      .op leaRM [5] [.m { base := some (.r 1), disp := 32 }],
      .op movOI32 [6] [.i 101],
      .op movOI32 [7] [.i 202],
      .op movOI32 [8] [.i 303],
      .op movOI32 [9] [.i 404],
      .call 1 [1] [10]
    ]
    term := .jmp { target := 1, args := [0, 10] }
  }
  let b1 : Block VReg := {
    params := [11, 12]
    body := #[]
    term := .jcc cmpMI8 [.r 11, .i 0] [] .signedGt { target := 2, args := [] } { target := 3, args := [] }
  }
  let b2 : Block VReg := {
    body := #[
      .op addMR [20] [.r 12, .r 2],
      .op addMR [21] [.r 20, .r 3],
      .op addMR [22] [.r 21, .r 4],
      .op addMR [23] [.r 22, .r 5],
      .op addMR [24] [.r 23, .r 6],
      .op addMR [25] [.r 24, .r 7],
      .op addMR [26] [.r 25, .r 8],
      .op addMR [27] [.r 26, .r 9],
      .op subMI8 [28] [.r 11, .i 1]
    ]
    term := .jmp { target := 1, args := [28, 27] }
  }
  let b3 : Block VReg := {
    body := #[
      .call 1 [12] [30],
      .op addRM [31] [.r 30, .r 2],
      .op addRM [32] [.r 31, .r 3],
      .op addRM [33] [.r 32, .r 4],
      .op addRM [34] [.r 33, .r 5],
      .op addRM [35] [.r 34, .r 6],
      .op addRM [36] [.r 35, .r 7],
      .op addRM [37] [.r 36, .r 8],
      .op addRM [38] [.r 37, .r 9]
    ]
    term := .ret [38]
  }
  { name := "loopCrossCallInvariants", params := [0, 1], results := 1, blocks := #[b0, b1, b2, b3] }

private def _guard_1 (_ : Unit) : Bool :=
  match checkAndCompare loopCrossCallInvariants [[0, 10], [1, 10], [6, 7], [15, 42]] with
    | .ok (p10, base) =>
        let loopP10 := stackTraffic (blockEdits p10 [1, 2])
        let loopBase := stackTraffic (blockEdits base [1, 2])
        loopP10 == 0 && loopP10 < loopBase
    | .error _ => false

/-! ## Kernel 2: Hot loop with a conditional (non-cold) call branch -/

private def loopConditionalCall : Func VReg :=
  let b0 : Block VReg := {
    body := #[
      .op leaRM [2] [.m { base := some (.r 1), disp := 8 }],
      .op leaRM [3] [.m { base := some (.r 1), disp := 16 }],
      .op leaRM [4] [.m { base := some (.r 1), disp := 24 }],
      .op leaRM [5] [.m { base := some (.r 1), disp := 32 }],
      .op movOI32 [6] [.i 17],
      .op movOI32 [7] [.i 29],
      .op movOI32 [8] [.i 43]
    ]
    term := .jmp { target := 1, args := [0, 1] }
  }
  let b1 : Block VReg := {
    params := [10, 11]
    body := #[]
    term := .jcc cmpMI8 [.r 10, .i 0] [] .signedGt { target := 2, args := [] } { target := 6, args := [] }
  }
  let b2 : Block VReg := {
    body := #[
      .op addMR [20] [.r 11, .r 2],
      .op addMR [21] [.r 20, .r 3],
      .op addMR [22] [.r 21, .r 4],
      .op addMR [23] [.r 22, .r 5],
      .op addMR [24] [.r 23, .r 6],
      .op addMR [25] [.r 24, .r 7],
      .op addMR [26] [.r 25, .r 8]
    ]
    term := .jcc testMI [.r 10, .i 3] [] .eq { target := 3, args := [] } { target := 4, args := [] }
  }
  let b3 : Block VReg := {
    body := #[.call 1 [26] [27]]
    term := .jmp { target := 5, args := [27] }
  }
  let b4 : Block VReg := {
    body := #[.op addMI8 [28] [.r 26, .i 1]]
    term := .jmp { target := 5, args := [28] }
  }
  let b5 : Block VReg := {
    params := [29]
    body := #[.op subMI8 [30] [.r 10, .i 1]]
    term := .jmp { target := 1, args := [30, 29] }
  }
  let b6 : Block VReg := {
    body := #[]
    term := .ret [11]
  }
  { name := "loopConditionalCall", params := [0, 1], results := 1, blocks := #[b0, b1, b2, b3, b4, b5, b6] }

private def _guard_2 (_ : Unit) : Bool :=
  match checkAndCompare loopConditionalCall [[0, 5], [1, 5], [7, 11], [12, 3]] with
    | .ok (p10, base) =>
        let fastP10 := stackTraffic (blockEdits p10 [1, 2, 4, 5])
        let fastBase := stackTraffic (blockEdits base [1, 2, 4, 5])
        fastP10 == 0 && fastP10 < fastBase
    | .error _ => false

/-! ## Kernel 3: 18 simultaneously live constants/`lea`s + hot loop accumulators -/

private def highPressureConstantsLoop : Func VReg :=
  let b0 : Block VReg := {
    body := #[
      .op movMI64 [2] [.i (X86.ImmKind.imm32.norm 11)],
      .op movMI64 [3] [.i (X86.ImmKind.imm32.norm 22)],
      .op movMI64 [4] [.i (X86.ImmKind.imm32.norm 33)],
      .op movMI64 [5] [.i (X86.ImmKind.imm32.norm 44)],
      .op movMI64 [6] [.i (X86.ImmKind.imm32.norm 55)],
      .op movMI64 [7] [.i (X86.ImmKind.imm32.norm 66)],
      .op movMI64 [8] [.i (X86.ImmKind.imm32.norm 77)],
      .op movMI64 [9] [.i (X86.ImmKind.imm32.norm 88)],
      .op movOI32 [10] [.i 99],
      .op movOI32 [11] [.i 111],
      .zero 12,
      .op leaRM [13] [.m { base := some (.r 1), disp := 64 }],
      .op leaRM [14] [.m { base := some (.r 1), disp := 8 }],
      .op leaRM [15] [.m { base := some (.r 1), disp := 16 }],
      .op leaRM [16] [.m { base := some (.r 1), disp := 24 }],
      .op leaRM [17] [.m { base := some (.r 1), disp := 32 }],
      .op leaRM [18] [.m { base := some (.r 1), disp := 40 }]
    ]
    term := .jmp { target := 1, args := [0, 14, 15, 16, 17, 18] }
  }
  let b1 : Block VReg := {
    params := [20, 21, 22, 23, 24, 25]
    body := #[]
    term := .jcc cmpMI8 [.r 20, .i 0] [] .signedGt { target := 2, args := [] } { target := 3, args := [] }
  }
  let b2 : Block VReg := {
    body := #[
      .op addRM [30] [.r 21, .r 2],
      .op xorRM [31] [.r 30, .r 3],
      .op addRM [32] [.r 22, .r 4],
      .op xorRM [33] [.r 32, .r 5],
      .op addRM [34] [.r 23, .r 6],
      .op xorRM [35] [.r 34, .r 7],
      .op addRM [36] [.r 24, .r 8],
      .op xorRM [37] [.r 36, .r 9],
      .op addRM [38] [.r 25, .r 10],
      .op xorRM [39] [.r 38, .r 11],
      .op addRM [40] [.r 39, .r 12],
      .op xorRM [41] [.r 40, .r 13],
      .op addMR [42] [.r 31, .r 33],
      .op addMR [43] [.r 33, .r 35],
      .op addMR [44] [.r 35, .r 37],
      .op addMR [45] [.r 37, .r 41],
      .op addMR [46] [.r 41, .r 42],
      .op subMI8 [47] [.r 20, .i 1]
    ]
    term := .jmp { target := 1, args := [47, 42, 43, 44, 45, 46] }
  }
  let b3 : Block VReg := {
    body := #[
      .op addRM [50] [.r 21, .r 22],
      .op addRM [51] [.r 50, .r 23],
      .op addRM [52] [.r 51, .r 24],
      .op addRM [53] [.r 52, .r 25]
    ]
    term := .ret [53]
  }
  { name := "highPressureConstantsLoop", params := [0, 1], results := 1, blocks := #[b0, b1, b2, b3] }

private def _guard_3 (_ : Unit) : Bool :=
  match checkAndCompare highPressureConstantsLoop [[0, 7], [1, 7], [5, 13], [10, 99]] with
    | .ok (p10, base) =>
        let loopP10 := stackTraffic (blockEdits p10 [1, 2])
        let loopBase := stackTraffic (blockEdits base [1, 2])
        loopP10 == 0 && loopP10 < loopBase &&
          p10.numSlots < base.numSlots &&
          stackTraffic p10.counts < stackTraffic base.counts
    | .error _ => false

-- Also verify `allowRbp := true` (14-register pool) on the 18-value high-pressure loop.
private def _guard_4 (_ : Unit) : Bool :=
  match checkAndCompare highPressureConstantsLoop [[0, 7], [5, 13]] { allowRbp := true } with
    | .ok (p10, base) =>
        let loopP10 := stackTraffic (blockEdits p10 [1, 2])
        loopP10 == 0 && p10.numSlots ≤ base.numSlots &&
          stackTraffic p10.counts ≤ stackTraffic base.counts
    | .error _ => false

/-! ## Kernel 4: Pre-call `.any`-def constants (`hasCallBeforeNextUse`) -/

private def preCallAnyDefConstants : Func VReg :=
  let b0 : Block VReg := {
    body := #[
      .op movMI64 [1] [.i (X86.ImmKind.imm32.norm 10)],
      .op movMI64 [2] [.i (X86.ImmKind.imm32.norm 20)],
      .op movMI64 [3] [.i (X86.ImmKind.imm32.norm 30)],
      .op movMI64 [4] [.i (X86.ImmKind.imm32.norm 40)],
      .op movMI64 [5] [.i (X86.ImmKind.imm32.norm 50)],
      .op movMI64 [6] [.i (X86.ImmKind.imm32.norm 60)],
      .op movMI64 [7] [.i (X86.ImmKind.imm32.norm 70)],
      .op movMI64 [8] [.i (X86.ImmKind.imm32.norm 80)],
      .op movMI64 [9] [.i (X86.ImmKind.imm32.norm 90)],
      .op movMI64 [10] [.i (X86.ImmKind.imm32.norm 100)],
      .call 1 [0] [11],
      .op addMR [12] [.r 11, .r 1],
      .op addMR [13] [.r 12, .r 2],
      .op addMR [14] [.r 13, .r 3],
      .op addMR [15] [.r 14, .r 4],
      .op addMR [16] [.r 15, .r 5],
      .op addMR [17] [.r 16, .r 6],
      .op addMR [18] [.r 17, .r 7],
      .op addMR [19] [.r 18, .r 8],
      .op addMR [20] [.r 19, .r 9],
      .op addMR [21] [.r 20, .r 10]
    ]
    term := .ret [21]
  }
  { name := "preCallAnyDefConstants", params := [0], results := 1, blocks := #[b0] }

private def _guard_5 (_ : Unit) : Bool :=
  match checkAndCompare preCallAnyDefConstants [[0], [7], [42]] with
    | .ok (p10, base) =>
        p10.counts.spills < base.counts.spills && stackTraffic p10.counts < stackTraffic base.counts
    | .error _ => false

/-! ## Kernel 5: Nested loops (outer loop with call, inner call-free hot loop) -/

private def nestedLoopSplit : Func VReg :=
  let b0 : Block VReg := {
    body := #[
      .op leaRM [3] [.m { base := some (.r 2), disp := 8 }],
      .op leaRM [4] [.m { base := some (.r 2), disp := 16 }],
      .op leaRM [5] [.m { base := some (.r 2), disp := 24 }],
      .op leaRM [6] [.m { base := some (.r 2), disp := 32 }],
      .op movOI32 [7] [.i 13],
      .op movOI32 [8] [.i 27],
      .op movOI32 [9] [.i 41],
      .op movOI32 [10] [.i 59]
    ]
    term := .jmp { target := 1, args := [0, 2] }
  }
  let b1 : Block VReg := {
    params := [11, 12]
    body := #[]
    term := .jcc cmpMI8 [.r 11, .i 0] [] .signedGt { target := 2, args := [] } { target := 6, args := [] }
  }
  let b2 : Block VReg := {
    body := #[.call 1 [12] [13]]
    term := .jmp { target := 3, args := [1, 13] }
  }
  let b3 : Block VReg := {
    params := [14, 15]
    body := #[]
    term := .jcc cmpMI8 [.r 14, .i 0] [] .signedGt { target := 4, args := [] } { target := 5, args := [] }
  }
  let b4 : Block VReg := {
    body := #[
      .op addMR [20] [.r 15, .r 3],
      .op addMR [21] [.r 20, .r 4],
      .op addMR [22] [.r 21, .r 5],
      .op addMR [23] [.r 22, .r 6],
      .op addMR [24] [.r 23, .r 7],
      .op addMR [25] [.r 24, .r 8],
      .op addMR [26] [.r 25, .r 9],
      .op addMR [27] [.r 26, .r 10],
      .op subMI8 [28] [.r 14, .i 1]
    ]
    term := .jmp { target := 3, args := [28, 27] }
  }
  let b5 : Block VReg := {
    body := #[.op subMI8 [29] [.r 11, .i 1]]
    term := .jmp { target := 1, args := [29, 15] }
  }
  let b6 : Block VReg := {
    body := #[]
    term := .ret [12]
  }
  { name := "nestedLoopSplit", params := [0, 1, 2], results := 1, blocks := #[b0, b1, b2, b3, b4, b5, b6] }

private def _guard_6 (_ : Unit) : Bool :=
  match checkAndCompare nestedLoopSplit [[0, 4, 5], [2, 3, 7], [3, 5, 11]] with
    | .ok (p10, base) =>
        let innerP10 := stackTraffic (blockEdits p10 [3, 4])
        let innerBase := stackTraffic (blockEdits base [3, 4])
        innerP10 == 0 && innerP10 < innerBase
    | .error _ => false

/-! ## Kernel 6: Diamond conditional call merging into a call-free join block -/

private def diamondJoinSplit : Func VReg :=
  let b0 : Block VReg := {
    body := #[
      .op leaRM [2] [.m { base := some (.r 1), disp := 8 }],
      .op leaRM [3] [.m { base := some (.r 1), disp := 16 }],
      .op leaRM [4] [.m { base := some (.r 1), disp := 24 }],
      .op leaRM [5] [.m { base := some (.r 1), disp := 32 }],
      .op movOI32 [6] [.i 7],
      .op movOI32 [7] [.i 13],
      .op movOI32 [8] [.i 19],
      .op movOI32 [9] [.i 23]
    ]
    term := .jcc cmpMI8 [.r 0, .i 0] [] .ne { target := 1, args := [] } { target := 2, args := [] }
  }
  let b1 : Block VReg := {
    body := #[.call 1 [1] [10]]
    term := .jmp { target := 3, args := [10] }
  }
  let b2 : Block VReg := {
    body := #[.op addMI8 [11] [.r 1, .i 5]]
    term := .jmp { target := 3, args := [11] }
  }
  let b3 : Block VReg := {
    params := [12]
    body := #[
      .op addMR [20] [.r 12, .r 2],
      .op addMR [21] [.r 20, .r 3],
      .op addMR [22] [.r 21, .r 4],
      .op addMR [23] [.r 22, .r 5],
      .op addMR [24] [.r 23, .r 6],
      .op addMR [25] [.r 24, .r 7],
      .op addMR [26] [.r 25, .r 8],
      .op addMR [27] [.r 26, .r 9]
    ]
    term := .ret [27]
  }
  { name := "diamondJoinSplit", params := [0, 1], results := 1, blocks := #[b0, b1, b2, b3] }

private def _guard_7 (_ : Unit) : Bool :=
  match checkAndCompare diamondJoinSplit [[0, 10], [1, 10], [0, 77], [5, 77]] with
    | .ok (p10, base) =>
        let joinP10 := stackTraffic (blockEdits p10 [3])
        let joinBase := stackTraffic (blockEdits base [3])
        joinP10 == 0 && joinP10 < joinBase
    | .error _ => false

/-! ## Non-regression: standard Lir kernels & randomized differential fuzzing -/

private def checkStandardKernels : Except String Unit := do
  let kernels : List Lir.Func :=
    [Lir.Kernels.fib, Lir.Kernels.sumLoop, Lir.Kernels.sumFrom, Lir.Kernels.gcd,
     Lir.Kernels.natAdd, Lir.Kernels.natSub, Lir.Kernels.natDiv, Lir.Kernels.natMod]
  for f in kernels do
    let q ← match Select.run (Lir.Kernels.program f) with
      | .ok (q, _) => pure q
      | .error e => throw s!"{f.name}: select: {e.text}"
    let gc ← GraphColor.run {} q.funcs[0]!
    if let .error e := Validate.func {} 0 q.funcs[0]! gc then
      throw s!"{f.name}: validator rejected P10: {e.text}"
    let xl ← Validate.run {} q [gc]
    for c in Lir.Kernels.cases.filter (·.kernel == f.name) do
      let args := c.args.map Lir.Kernels.tag
      let mem := Region.initial 0
      let want := IxCCTests.Xv.Diff.expected c.expect
      match c.charges with
      | some k =>
          unless light (Xl.eval xl {} k args mem Region.ctx) == want do
            throw s!"{f.name} {c.args}: mismatch at clock {k}"
          if k > 0 then
            unless light (Xl.eval xl {} (k - 1) args mem Region.ctx) == .timeout do
              throw s!"{f.name} {c.args}: expected timeout at clock {k - 1}"
      | none =>
          unless light (Xl.eval xl {} 1000000 args mem Region.ctx) == want do
            throw s!"{f.name} {c.args}: mismatch"

private def _guard_8 (_ : Unit) : Bool :=
  checkStandardKernels.toBool

/-- Differential fuzzing over `count` generated Lir programs (critical-edge split,
selected, allocated in deterministic + chaos modes, validated, and checked for
bit-exact `Xv.eval == Xl.eval` agreement). -/
private def fuzzCheck (count : Nat) : Except String Unit := do
  let cfg : Gen.Config := { maxBlocks := 60 }
  for n in [:count] do
    let seed := Rng.derive 0x50117001 n
    let (raw, _) := Gen.program cfg seed
    let p := raw.splitCriticalEdges
    let args := Gen.mainArgs raw seed
    match Select.run p with
    | .error _ => continue
    | .ok (q, _) =>
        let env : Xl.Env :=
          if n % 3 == 0 then { allowRbp := true }
          else if n % 3 == 1 then
            { clobbers := fun g => if g % 2 == 1 then [.rax, .rdx, .rcx, .rdi] else X86.SysV.callerSaved.toList }
          else {}
        for (tag, chaos) in [("det", ({} : Chaos)), ("chaos", Chaos.ofSeed (seed + 1))] do
          let mut outs : Array Output := #[]
          for fi in [:q.funcs.size] do
            match GraphColor.run env q.funcs[fi]! chaos with
            | .error e => throw s!"prog {n} ({tag}) fn {fi}: GraphColor error: {e}"
            | .ok o =>
                match Validate.func env fi q.funcs[fi]! o with
                | .ok () => outs := outs.push o
                | .error e => throw s!"prog {n} ({tag}) fn {fi}: Validate rejected: {e.text}"
          let xl ← match Validate.run env q outs.toList with
            | .error e => throw s!"prog {n} ({tag}): Validate.run error: {e}"
            | .ok xl => pure xl
          match checkDiff q xl env args seed with
          | .error e => throw s!"prog {n} ({tag}): diff error: {e}"
          | .ok () => pure ()

private def _guard_9 (_ : Unit) : Bool :=
  (fuzzCheck 40).toBool

/-! ## GraphColor budget caps (`d22b2c66b8`) -/

private def _guard_10 (_ : Unit) : Bool :=
  GraphColor.maxVRegs == 8000 && GraphColor.maxLive == 400 && GraphColor.maxEdges == 500000

/-! ## Kernel 7: 64-bit limb/crypto inner loop with `mulx` + cross-call invariants -/

private def mulx64 : X86.Op := X86.Op.mulxVRM .w64

/-- Outer calls before and after a call-free 64-bit `mulx` limb loop with 6
cross-call loop invariants (pointers/constants) plus loop-carried accumulators.
Splitting must eliminate all inner-loop stack traffic while avoiding `rdx` for
loop-invariant caller-saved promotions. -/
private def limbLoopCrossCallSplit : Func VReg :=
  let b0 : Block VReg := {
    body := #[
      .op leaRM [2] [.m { base := some (.r 1), disp := 8 }],
      .op leaRM [3] [.m { base := some (.r 1), disp := 16 }],
      .op leaRM [4] [.m { base := some (.r 1), disp := 24 }],
      .op movOI32 [5] [.i 0x10001],
      .op movOI32 [6] [.i 0x20003],
      .op movOI32 [7] [.i 0x30005],
      .call 1 [1] [10]
    ]
    term := .jmp { target := 1, args := [0, 10, 1] }
  }
  let b1 : Block VReg := {
    params := [11, 12, 13]
    body := #[]
    term := .jcc cmpMI8 [.r 11, .i 0] [] .signedGt { target := 2, args := [] } { target := 3, args := [] }
  }
  let b2 : Block VReg := {
    body := #[
      .op mulx64 [20, 21] [.r 12, .r 5],
      .op addMR [22] [.r 20, .r 2],
      .op xorRM [23] [.r 22, .r 3],
      .op addMR [24] [.r 23, .r 21],
      .op addMR [25] [.r 24, .r 4],
      .op xorRM [26] [.r 25, .r 6],
      .op addMR [27] [.r 13, .r 7],
      .op addMR [28] [.r 27, .r 26],
      .op subMI8 [29] [.r 11, .i 1]
    ]
    term := .jmp { target := 1, args := [29, 26, 28] }
  }
  let b3 : Block VReg := {
    body := #[
      .call 1 [12] [30],
      .op addMR [31] [.r 30, .r 2],
      .op addMR [32] [.r 31, .r 3],
      .op addMR [33] [.r 32, .r 4],
      .op addMR [34] [.r 33, .r 5],
      .op addMR [35] [.r 34, .r 6],
      .op addMR [36] [.r 35, .r 7],
      .op addMR [37] [.r 36, .r 13]
    ]
    term := .ret [37]
  }
  { name := "limbLoopCrossCallSplit", params := [0, 1], results := 1, blocks := #[b0, b1, b2, b3] }

private def _guard_11 (_ : Unit) : Bool :=
  match checkAndCompare limbLoopCrossCallSplit [[0, 7], [1, 7], [5, 13], [8, 99]] with
    | .ok (p10, base) =>
        let loopP10 := stackTraffic (blockEdits p10 [1, 2])
        let loopBase := stackTraffic (blockEdits base [1, 2])
        loopP10 == 0 && loopP10 < loopBase
    | .error _ => false

private def _guard_12 (_ : Unit) : Bool :=
  match checkAndCompare limbLoopCrossCallSplit [[0, 7], [5, 13]] { allowRbp := true } with
    | .ok (p10, base) =>
        let loopP10 := stackTraffic (blockEdits p10 [1, 2])
        let loopBase := stackTraffic (blockEdits base [1, 2])
        loopP10 == 0 && loopP10 ≤ loopBase
    | .error _ => false

/-! ## `Validate` positive & negative (planted-defect) tests -/

private def expectReject (env : Xl.Env) (f : Func VReg) (o : Output)
    (want : Validate.Code) : Bool :=
  match Validate.func env 0 f o with
  | .error e => e.code == want
  | .ok () => false

private def expectProgReject (env : Xl.Env) (p : VProgram) (outs : List Output) : Bool :=
  match Validate.run env p outs with
  | .error _ => true
  | .ok _ => false

-- Positive: valid single-block `add` certificate passes `Validate.func` and `Validate.run`.
private def goodAddFunc : Func VReg :=
  { name := "goodAdd", params := [0, 1], results := 1, blocks := #[
      { body := #[.op addMR [2] [.r 0, .r 1]]
        term := .ret [2] }
    ] }

private def goodAddOut : Output :=
  { blocks := [
      { locs := [[.reg .rdi, .reg .rsi, .reg .rdi]]
        termLocs := [.reg .rax]
        edits := [(1, .move (.reg .rax) (.reg .rdi))]
        cert := [(.reg .rdi, [0]), (.reg .rsi, [1])] }
    ]
    numSlots := 0 }

private def _guard_13 (_ : Unit) : Bool :=
  (Validate.func {} 0 goodAddFunc goodAddOut).toBool &&
    (Validate.run {} { funcs := #[goodAddFunc], main := 0 } [goodAddOut]).toBool

-- Negative 1a (bad aliasing): two distinct defs of `mulx` share `.reg .rbx`.
private def badAliasFunc : Func VReg :=
  { name := "badAlias", params := [0, 1], results := 1, blocks := #[
      { body := #[.op mulx64 [2, 3] [.r 0, .r 1]]
        term := .ret [2] }
    ] }

private def badAliasDupDefOut : Output :=
  { blocks := [
      { locs := [[.reg .rax, .reg .rdx, .reg .rbx, .reg .rbx]]
        termLocs := [.reg .rax]
        edits := [(0, .move (.reg .rax) (.reg .rdi)), (0, .move (.reg .rdx) (.reg .rsi))]
        cert := [(.reg .rdi, [0]), (.reg .rsi, [1])] }
    ]
    numSlots := 0 }

private def _guard_14 (_ : Unit) : Bool :=
  expectReject {} badAliasFunc badAliasDupDefOut .alias &&
    expectProgReject {} { funcs := #[badAliasFunc], main := 0 } [badAliasDupDefOut]

-- Negative 1b (bad aliasing): duplicate call return vregs.
private def badAliasCallFunc : Func VReg :=
  { name := "badAliasCall", params := [0], results := 1, blocks := #[
      { body := #[.call 1 [0] [2, 2]]
        term := .ret [2] }
    ] }

private def badAliasCallOut : Output :=
  { blocks := [
      { locs := [[.reg .rdi, .reg .rax, .reg .rdx]]
        termLocs := [.reg .rax]
        edits := []
        cert := [(.reg .rdi, [0])] }
    ]
    numSlots := 0 }

private def _guard_15 (_ : Unit) : Bool :=
  expectReject {} badAliasCallFunc badAliasCallOut .alias

-- Negative 2a (bad constraint): `.reg`-constrained `lea` base placed in `.slot 0`.
private def badConBaseFunc : Func VReg :=
  { name := "badConBase", params := [0], results := 1, blocks := #[
      { body := #[.op leaRM [2] [.m { base := some (.r 0), disp := 8 }]]
        term := .ret [2] }
    ] }

private def badConRegInSlotOut : Output :=
  { blocks := [
      { locs := [[.slot 0, .reg .rax]]
        termLocs := [.reg .rax]
        edits := [(0, .move (.slot 0) (.reg .rdi))]
        cert := [(.reg .rdi, [0])] }
    ]
    numSlots := 1 }

private def _guard_16 (_ : Unit) : Bool :=
  expectReject {} badConBaseFunc badConRegInSlotOut .constraint &&
    expectProgReject {} { funcs := #[badConBaseFunc], main := 0 } [badConRegInSlotOut]

-- Negative 2b (bad constraint): `mulx` fixed `.rdx` implicit input assigned `.reg .rcx`.
private def badConFixedOut : Output :=
  { blocks := [
      { locs := [[.reg .rax, .reg .rcx, .reg .rbx, .reg .r8]]
        termLocs := [.reg .rax]
        edits := [(0, .move (.reg .rax) (.reg .rdi)), (0, .move (.reg .rcx) (.reg .rsi))]
        cert := [(.reg .rdi, [0]), (.reg .rsi, [1])] }
    ]
    numSlots := 0 }

private def _guard_17 (_ : Unit) : Bool :=
  expectReject {} badAliasFunc badConFixedOut .constraint

-- Negative 3 (clobbered live): caller-saved `.rsi` assumed live across `call 1`.
private def clobberedLiveFunc : Func VReg :=
  { name := "clobberedLive", params := [0, 1], results := 1, blocks := #[
      { body := #[.call 1 [0] [2]]
        term := .ret [1] }
    ] }

private def clobberedLiveOut : Output :=
  { blocks := [
      { locs := [[.reg .rdi, .reg .rax]]
        termLocs := [.reg .rax]
        edits := [(1, .move (.reg .rax) (.reg .rsi))]
        cert := [(.reg .rdi, [0]), (.reg .rsi, [1])] }
    ]
    numSlots := 0 }

private def helperOut : Output :=
  { blocks := [
      { locs := [[.reg .rdi, .reg .rdi]]
        termLocs := [.reg .rax]
        edits := [(1, .move (.reg .rax) (.reg .rdi))]
        cert := [(.reg .rdi, [0])] }
    ]
    numSlots := 0 }

private def _guard_18 (_ : Unit) : Bool :=
  expectReject {} clobberedLiveFunc clobberedLiveOut .unknownSource &&
    expectProgReject {} { funcs := #[clobberedLiveFunc, helperFunc], main := 0 }
      [clobberedLiveOut, helperOut]

-- Negative 3b (clobbered live at ret): caller-saved `.rax` returned as live param `1` after clobber.
private def clobberedRetOut : Output :=
  { blocks := [
      { locs := [[.reg .rdi, .reg .rax]]
        termLocs := [.reg .rax]
        edits := []
        cert := [(.reg .rdi, [0]), (.reg .rsi, [1])] }
    ]
    numSlots := 0 }

private def _guard_19 (_ : Unit) : Bool :=
  expectReject {} clobberedLiveFunc clobberedRetOut .useMissing

-- Negative 4a (missing slot): operand uses `.slot 0` while `numSlots := 0`.
private def missingSlotOpOut : Output :=
  { blocks := [
      { locs := [[.slot 0, .reg .rsi, .slot 0]]
        termLocs := [.reg .rax]
        edits := []
        cert := [(.reg .rdi, [0]), (.reg .rsi, [1])] }
    ]
    numSlots := 0 }

private def _guard_20 (_ : Unit) : Bool :=
  expectReject {} goodAddFunc missingSlotOpOut .cellRange &&
    expectProgReject {} { funcs := #[goodAddFunc], main := 0 } [missingSlotOpOut]

-- Negative 4b (missing slot in move): move targets `.slot 2` while `numSlots := 1`.
private def missingSlotMoveOut : Output :=
  { blocks := [
      { locs := [[.reg .rdi, .reg .rsi, .reg .rdi]]
        termLocs := [.reg .rax]
        edits := [(0, .move (.slot 2) (.reg .rdi)), (1, .move (.reg .rax) (.reg .rdi))]
        cert := [(.reg .rdi, [0]), (.reg .rsi, [1])] }
    ]
    numSlots := 1 }

private def _guard_21 (_ : Unit) : Bool :=
  expectReject {} goodAddFunc missingSlotMoveOut .cellRange

-- Negative 4c (reserved registers): `.rsp`, `.r15`, and `.rbp` when `!allowRbp`.
private def reservedOut (r : X86.GPR) : Output :=
  { blocks := [
      { locs := [[.reg r, .reg .rsi, .reg r]]
        termLocs := [.reg .rax]
        edits := [(0, .move (.reg r) (.reg .rdi)), (1, .move (.reg .rax) (.reg r))]
        cert := [(.reg .rdi, [0]), (.reg .rsi, [1])] }
    ]
    numSlots := 0 }

private def _guard_22 (_ : Unit) : Bool :=
  expectReject {} goodAddFunc (reservedOut .rsp) .reserved &&
    expectReject {} goodAddFunc (reservedOut .r15) .reserved &&
    expectReject {} goodAddFunc (reservedOut .rbp) .reserved

-- Negative 5 (bad move / bad tie / bad entry / bad edge / missing block).
private def cellMoveOut : Output :=
  { blocks := [
      { locs := [[.reg .rdi, .reg .rsi, .reg .rdi]]
        termLocs := [.reg .rax]
        edits := [(0, .move (.slot 0) (.reg .rdi)), (0, .move (.slot 1) (.slot 0)),
                  (1, .move (.reg .rax) (.reg .rdi))]
        cert := [(.reg .rdi, [0]), (.reg .rsi, [1])] }
    ]
    numSlots := 2 }

private def brokenTieOut : Output :=
  { blocks := [
      { locs := [[.reg .rdi, .reg .rsi, .reg .rax]]
        termLocs := [.reg .rax]
        edits := []
        cert := [(.reg .rdi, [0]), (.reg .rsi, [1])] }
    ]
    numSlots := 0 }

private def badEntryOut : Output :=
  { blocks := [
      { locs := [[.reg .rdi, .reg .rsi, .reg .rdi]]
        termLocs := [.reg .rax]
        edits := [(1, .move (.reg .rax) (.reg .rdi))]
        cert := [(.reg .rdi, [0]), (.reg .rsi, [0, 1])] }
    ]
    numSlots := 0 }

private def badEdgeFunc : Func VReg :=
  { name := "badEdge", params := [0], results := 1, blocks := #[
      { term := .jmp { target := 1, args := [0] } },
      { params := [1], term := .ret [1] }
    ] }

private def badEdgeOut : Output :=
  { blocks := [
      { locs := [], termLocs := [], edits := [], cert := [(.reg .rdi, [0])] },
      { locs := [], termLocs := [.reg .rax], edits := [(0, .move (.reg .rax) (.reg .rsi))],
        cert := [(.reg .rsi, [1])] }
    ]
    numSlots := 0 }

private def badTargetFunc : Func VReg :=
  { name := "badTarget", params := [0], results := 1, blocks := #[
      { term := .jmp { target := 99, args := [] } }
    ] }

private def badTargetOut : Output :=
  { blocks := [{ locs := [], termLocs := [], edits := [], cert := [(.reg .rdi, [0])] }]
    numSlots := 0 }

private def _guard_23 (_ : Unit) : Bool :=
  expectReject {} goodAddFunc cellMoveOut .cellMove &&
    expectReject {} goodAddFunc brokenTieOut .tie &&
    expectReject {} goodAddFunc badEntryOut .entry &&
    expectReject {} badEdgeFunc badEdgeOut .edge &&
    expectReject {} badTargetFunc badTargetOut .missingBlock


/-- Compiled entry point for `tests-guards` (replaces elaboration-time `#guard`s). -/
def runChecks : IO (Nat × Nat) := do
  let r ← IxCCTests.GuardRunner.Runner.new "Xv.AllocSplitTests"
  r.check "L162" (_guard_1 ())
  r.check "L220" (_guard_2 ())
  r.check "L291" (_guard_3 ())
  r.check "L301" (_guard_4 ())
  r.check "L339" (_guard_5 ())
  r.check "L398" (_guard_6 ())
  r.check "L445" (_guard_7 ())
  r.check "L481" (_guard_8 ())
  r.check "L517" (_guard_9 ())
  r.check "L521" (_guard_10 ())
  r.check "L578" (_guard_11 ())
  r.check "L585" (_guard_12 ())
  r.check "L621" (_guard_13 ())
  r.check "L640" (_guard_14 ())
  r.check "L659" (_guard_15 ())
  r.check "L677" (_guard_16 ())
  r.check "L690" (_guard_17 ())
  r.check "L717" (_guard_18 ())
  r.check "L731" (_guard_19 ())
  r.check "L743" (_guard_20 ())
  r.check "L756" (_guard_21 ())
  r.check "L768" (_guard_22 ())
  r.check "L824" (_guard_23 ())
  r.finish

end IxCCTests.Xv.AllocSplitTests
