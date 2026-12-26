import IxCC.Backend
import IxCC.X86.Layout.Order
import IxCC.X86.Layout.Proof.Order
import IxCC.Lir.Gc
import IxCC.Lir.Proof.Gc
import IxCC.Xv.Select.Basic
import IxCCTests.Backend.Support
import IxCCTests.GuardRunner

/-!
# Global `.text.cold` Suffix Splitting & Certified `Lir.Gc.compact` Tests

Verifies:
1. **Global `.text.cold` layout suffix (`X86.Layout.Order`)**:
   - Multi-function programs with per-function cold slow/error paths emit a single
     global trailing `.text.cold` suffix (`o.length = shape.groups.length + 1`).
   - Every hot block strictly precedes every cold block in `o.flatten` and in the
     linearized program, yielding strictly tighter hot block spans and shorter
     hot-to-hot `.text` byte distances than legacy interleaved per-group layout.
   - `Order.check` accepts both global-cold and legacy per-group orders, and rejects
     hot blocks placed in `coldTail`, extra trailing buckets, and duplicates.
   - Full `Backend.emit` + 3-level execution parity (`Xl` == typed `X86` == ELF `ByteEval`)
     across both hot and cold execution paths.
2. **Certified physical dead-function compaction (`Lir.Gc.compact`)**:
   - Physically compacts a 120-function `Lir.Program` (20 scattered reachable functions
     using `.call` + `.tail` + recursion + branches, and 100 unreachable procs including
     dead cycles) down to 20 functions with bit-exact `Lir.eval` parity.
   - Verifies multi-export retention (`compactExports`), idempotence, and OOB non-aliasing.
-/

set_option autoImplicit false

set_option compiler.extract_closed false

namespace IxCCTests.X86.ColdSplitTests

open IxCC IxCC.Lir IxCC.Xv IxCC.Xv.Stacking IxCC.X86 IxCC.X86.Layout
open IxCCTests.Backend

private def r (g : GPR) : Loc := .reg g
private def addMR : Op := Select.row .add .w64 .MR
private def addMI8 : Op := Select.row .add .w64 .MI8
private def cmpMI8 : Op := Select.row .cmp .w64 .MI8

private def testProv : ELF.Provenance :=
  .ixir1Policy (IxCC.Ixon.Address.replicate 0x55) 1 1

private def word1Reps : FunId → Option (List ArgRep) :=
  fun _ => some [.word]

private def envRbp : Xl.Env := { allowRbp := true }

/-! ## 1. Global `.text.cold` Suffix Splitting & Hot-Span Reduction -/

-- Helper function with hot fast path and 2 cold slow/error blocks (`cold := true`)
private def hotColdHelper (threshold delta : UInt64) : Func Loc :=
  { params := [r .rdi], results := 1
    blocks := #[
      -- block 0 (hot entry): if rdi == threshold jump to cold block 2, else hot block 1
      { body := #[]
        term := .jcc cmpMI8 [.r (r .rdi), .i threshold] [] .eq { target := 2 } { target := 1 } },
      -- block 1 (hot fast path): return rdi + delta
      { body := #[.move (r .rax) (r .rdi), .op addMI8 [r .rax] [.r (r .rax), .i delta]]
        term := .ret [r .rax] },
      -- block 2 (cold slow path 1): jump to cold block 3
      { body := #[
          .move (r .rax) (r .rdi),
          .op addMI8 [r .rax] [.r (r .rax), .i 10],
          .op addMI8 [r .rax] [.r (r .rax), .i 20],
          .op addMI8 [r .rax] [.r (r .rax), .i 30]]
        term := .jmp { target := 3 }
        cold := true },
      -- block 3 (cold slow path 2): add more and return
      { body := #[
          .op addMI8 [r .rax] [.r (r .rax), .i 40],
          .op addMI8 [r .rax] [.r (r .rax), .i 50]]
        term := .ret [r .rax]
        cold := true }] }

-- Multi-function program: main calls 3 helpers, each with hot + 2 large cold blocks
private def multiHotColdProg : LProgram :=
  { funcs := #[
      { conv := .sysvExport "t_cold_split"
        params := [r .rdi], results := 1
        blocks := #[
          { body := #[
              .move (r .rbx) (r .rdi),
              .call 1 [r .rdi] [r .rax],
              .move (r .rbp) (r .rax),
              .move (r .rdi) (r .rbx),
              .call 2 [r .rdi] [r .rax],
              .op addMR [r .rbp] [.r (r .rbp), .r (r .rax)],
              .move (r .rdi) (r .rbx),
              .call 3 [r .rdi] [r .rax],
              .op addMR [r .rax] [.r (r .rax), .r (r .rbp)]]
            term := .jcc cmpMI8 [.r (r .rbx), .i 99] [] .eq { target := 2 } { target := 1 } },
          { body := #[]
            term := .ret [r .rax] },
          { body := #[
              .op addMI8 [r .rax] [.r (r .rax), .i 7],
              .op addMI8 [r .rax] [.r (r .rax), .i 11]]
            term := .ret [r .rax]
            cold := true }] },
      hotColdHelper 1 3,
      hotColdHelper 2 5,
      hotColdHelper 3 7]
    main := 0 }

private def stackedHotCold : Option (X86.Program × Layout.Shape) :=
  match Stacking.run multiHotColdProg (Stacking.produce multiHotColdProg) word1Reps envRbp with
  | .ok st => some (Layout.tunnel st.program, st.shape)
  | .error _ => none

-- Legacy per-group interleaved order (each group appends its own cold blocks)
private def legacyOrder (p : X86.Program) (s : Layout.Shape) : Layout.Order :=
  let m := blockMap p
  let seen := reachable p s.roots
  s.groups.map (groupOrder m seen)

-- 1a. `Order.produce` passes `Order.check`, emits a trailing `.text.cold` bucket, and
-- strictly separates all hot blocks before all cold blocks across all functions.
private def _guard_1 (_ : Unit) : Bool :=
  stackedHotCold.any fun (p, s) =>
    let o := Order.produce p s
    let hotFlat := (o.take s.groups.length).flatten
    let coldFlat := (o.drop s.groups.length).flatten
    let flat := o.flatten
    Order.check p s o &&
    Order.check p s (legacyOrder p s) &&
    o.length == s.groups.length + 1 &&
    coldFlat.length ≥ 7 &&
    hotFlat.all (fun b => !isColdInShape s b) &&
    coldFlat.all (isColdInShape s) &&
    -- Every hot block has a strictly smaller position in `flat` than every cold block
    (flat.zipIdx.all fun (b, i) =>
      if isColdInShape s b then i ≥ hotFlat.length else i < hotFlat.length)

-- 1b. Strictly tighter hot block span AND strictly shorter hot `.text` byte span vs legacy interleaved layout
private def hotSpanMetrics (p : X86.Program) (s : Layout.Shape) (o : Layout.Order) : Option (Nat × Nat) :=
  match Layout.run p s o with
  | .error _ => none
  | .ok (q, pos) =>
      match q.checkK with
      | .error _ => none
      | .ok qc =>
          let plan := Layout.planForProgramK q { relaxShort := true, alignLoops := true }
          match X86.StreamCompact.encodeKWith qc plan with
          | .error _ => none
          | .ok enc =>
              let hotOld := o.flatten.filter fun b => !isColdInShape s b
              let hotPos := hotOld.filterMap fun b => pos.get? b
              let maxIdx := hotPos.foldl max 0
              let maxByte := hotPos.foldl (fun acc idx => max acc (enc.output.blockOffsets[idx]?.getD 0)) 0
              some (maxIdx, maxByte)

private def _guard_2 (_ : Unit) : Bool :=
  stackedHotCold.any fun (p, s) =>
    match hotSpanMetrics p s (Order.produce p s), hotSpanMetrics p s (legacyOrder p s) with
    | some (idxNew, byteNew), some (idxOld, byteOld) =>
        idxNew < idxOld && byteNew < byteOld
    | _, _ => false

-- 1c. Negative controls on `Order.check`: hot block in coldTail, extra bucket, duplicate across hot/cold
private def _guard_3 (_ : Unit) : Bool :=
  stackedHotCold.any fun (p, s) =>
    let o := Order.produce p s
    let hotFlat := (o.take s.groups.length).flatten
    let coldFlat := (o.drop s.groups.length).flatten
    let hotSample := hotFlat.headD 0
    -- Moving a hot block into `coldTail` fails `Order.check`
    !Order.check p s ((o.take s.groups.length).map (fun g => g.filter (· != hotSample)) ++ [hotSample :: coldFlat]) &&
    -- An extra trailing bucket (`length = groups.length + 2`) fails `Order.check`
    !Order.check p s (o ++ [[]]) &&
    -- Duplicating a hot block into `coldTail` fails `Order.check`
    !Order.check p s (o.take s.groups.length ++ [hotSample :: coldFlat])

-- 1d. Full `Backend.emit` + 3-level parity (`Xl` == typed `X86` == ELF `ByteEval`) on both hot & cold paths!
private def _guard_4 (_ : Unit) : Bool :=
  match Backend.emit multiHotColdProg { provenance := testProv, reps := word1Reps, env := envRbp } with
    | .error _ => false
    | .ok art =>
        ([[0], [1], [2], [3], [10], [99]] : List (List X86.Word)).all fun args =>
          match runOne multiHotColdProg art [.word] envRbp 400 0 defaultBudget args (fuel := 20000) with
          | .ok res => res.exit.isSome
          | .error _ => false

/-! ## 2. Certified Physical `Lir.Gc.compact` (120 → 20 Functions + Bit-Exact `Lir.eval` Parity) -/

-- Build a 120-function LIR program with 20 scattered reachable functions and 100 unreachable procs.
-- Reachable old IDs: `0, 6, 12, 18, ..., 114` (20 functions, stride 6 across `0..119`).
-- - Functions `0, 6, ..., 102` (first 18) call the next reachable function via `.call` (`i + 6`) and add `1`.
-- - Function `108` tail-calls function `114` via `.tail` with `x + 2`.
-- - Function `114` recursively decrements via `.call 114` when `x > 5` else returns `x * 2`.
-- - The remaining 100 functions (all `i % 6 != 0`) are unreachable dead runtime procs
--   (including mutual call cycles `(i → i + 1)` and traps).
private def makeReachableFunc (idx : Nat) : Lir.Func :=
  if idx == 114 then
    { name := s!"reach_{idx}"
      params := [0], results := 1
      blocks := #[
        { body := #[]
          term := .br .ugt .w64 (.v 0) (.imm 5) ⟨1, []⟩ ⟨2, []⟩ },
        { body := #[
            .assign 1 (.bin .sub .w64 (.v 0) (.imm 1)),
            .call [2] 114 [.v 1],
            .assign 3 (.bin .add .w64 (.v 2) (.imm 3))]
          term := .ret [.v 3] },
        { body := #[.assign 4 (.bin .add .w64 (.v 0) (.v 0))]
          term := .ret [.v 4] }] }
  else if idx == 108 then
    { name := s!"reach_{idx}"
      params := [0], results := 1
      blocks := #[
        { body := #[.assign 1 (.bin .add .w64 (.v 0) (.imm 2))]
          term := .tail 114 [.v 1] }] }
  else
    { name := if idx == 0 then "gc_main" else s!"reach_{idx}"
      conv := if idx == 0 then .sysvExport "gc_main" else .internal
      params := [0], results := 1
      blocks := #[
        { body := #[
            .call [1] (idx + 6) [.v 0],
            .assign 2 (.bin .add .w64 (.v 1) (.imm 1))]
          term := .ret [.v 2] }] }

private def makeDeadFunc (idx : Nat) : Lir.Func :=
  if idx % 2 == 1 then
    -- Dead cycle calling another dead proc (`idx + 1`, unless that's divisible by 6)
    let target := if (idx + 1) % 6 == 0 then idx else idx + 1
    { name := s!"dead_{idx}"
      params := [0], results := 1
      blocks := #[
        { body := #[.call [1] target [.v 0]]
          term := .ret [.v 1] }] }
  else
    { name := s!"dead_{idx}"
      params := [0], results := 1
      blocks := #[
        { body := #[]
          term := .fail .heap }] }

private def big120Prog : Lir.Program :=
  let funcs := (List.range 120).map fun i =>
    if i % 6 == 0 then makeReachableFunc i else makeDeadFunc i
  { funcs := funcs.toArray, main := 0 }

private def _guard_5 (_ : Unit) : Bool :=
  big120Prog.funcs.size == 120

private def big120Compacted : Lir.Program × Array (Option FunId) :=
  Lir.Gc.compact [0] big120Prog

-- Exact physical compaction: 120 functions → 20 functions (100 unreachable procs physically removed!)
private def _guard_6 (_ : Unit) : Bool :=
  big120Compacted.1.funcs.size == 20
private def _guard_7 (_ : Unit) : Bool :=
  big120Compacted.2.size == 120
private def _guard_8 (_ : Unit) : Bool :=
  (big120Compacted.2.toList.filter Option.isSome).length == 20
private def _guard_9 (_ : Unit) : Bool :=
  (big120Compacted.2.toList.filter Option.isNone).length == 100

-- Every `i % 6 == 0` maps to `some (i / 6)` and every `i % 6 != 0` maps to `none`
private def _guard_10 (_ : Unit) : Bool :=
  (List.range 120).all fun i =>
    if i % 6 == 0 then big120Compacted.2[i]? == some (some (i / 6))
    else big120Compacted.2[i]? == some none

-- Idempotence: compacting an already-compacted program retains all 20 functions
private def _guard_11 (_ : Unit) : Bool :=
  (Lir.Gc.compact [big120Compacted.1.main] big120Compacted.1).1.funcs.size == 20

-- Bit-exact `Lir.eval` parity across diverse inputs (including recursion in fn 114 and tail-call in fn 108)
private def emptyMem : X86.Memory :=
  { bytes := fun _ => 0, readable := fun _ => false, writable := fun _ => false }

private def _guard_12 (_ : Unit) : Bool :=
  ([0, 1, 3, 5, 8, 12] : List X86.Word).all fun x =>
    let rOrig := Lir.eval big120Prog 500 [x] emptyMem 0
    let rComp := Lir.eval big120Compacted.1 500 [x] emptyMem 0
    match rOrig, rComp with
    | .ok (v1, _), .ok (v2, _) => v1 == v2 && v1.length == 1
    | _, _ => false

-- Exact value sanity check: for x = 0, tail-call adds 2 → fn 114 gets 2 ≤ 5 → returns 4; 18 calls add 18 → 22!
private def _guard_13 (_ : Unit) : Bool :=
  match Lir.eval big120Compacted.1 500 [0] emptyMem 0 with
    | .ok ([v], _) => v == 22
    | _ => false

-- For x = 6, tail-call adds 2 → fn 114 gets 8 → recurses 3 times to 5 (5*2 + 3*3 = 19) + 18 = 37!
private def _guard_14 (_ : Unit) : Bool :=
  match Lir.eval big120Compacted.1 500 [6] emptyMem 0 with
    | .ok ([v], _) => v == 37
    | _ => false

-- Multi-export compaction (`compactExports`): 2 `.sysvExport` roots + 50 dead procs → keeps both exports & callees
private def multiExportLir : Lir.Program :=
  let funcs := (List.range 55).map fun i =>
    if i == 0 then
      { name := "exp_a", conv := .sysvExport "exp_a", params := [0], results := 1
        blocks := #[{ body := #[.call [1] 40 [.v 0]], term := .ret [.v 1] }] }
    else if i == 40 then
      { name := "helper_a", params := [0], results := 1
        blocks := #[{ body := #[.assign 1 (.bin .add .w64 (.v 0) (.imm 10))], term := .ret [.v 1] }] }
    else if i == 25 then
      { name := "exp_b", conv := .sysvExport "exp_b", params := [0], results := 1
        blocks := #[{ body := #[.assign 1 (.bin .add .w64 (.v 0) (.imm 1))], term := .tail 50 [.v 1] }] }
    else if i == 50 then
      { name := "helper_b", params := [0], results := 1
        blocks := #[{ body := #[.assign 1 (.bin .mul .w64 (.v 0) (.imm 3))], term := .ret [.v 1] }] }
    else
      makeDeadFunc i
  { funcs := funcs.toArray, main := 0 }

private def _guard_15 (_ : Unit) : Bool :=
  match Lir.Gc.compactExports multiExportLir with
    | (q, map) =>
        q.funcs.size == 4 &&
        match map[25]? with
        | some (some b') =>
            let okA := match Lir.eval multiExportLir 100 [7] emptyMem 0, Lir.eval q 100 [7] emptyMem 0 with
              | .ok ([v1], _), .ok ([v2], _) => v1 == 17 && v2 == 17
              | _, _ => false
            let okB := match Lir.eval { multiExportLir with main := 25 } 100 [7] emptyMem 0,
                             Lir.eval { q with main := b' } 100 [7] emptyMem 0 with
              | .ok ([v1], _), .ok ([v2], _) => v1 == 24 && v2 == 24
              | _, _ => false
            okA && okB
        | _ => false

-- Out-of-bounds call target stays out-of-bounds (`stuck`) after compaction (never aliases fn 0)
private def oobCallProg : Lir.Program :=
  { funcs := #[
      { name := "main", params := [0], results := 1
        blocks := #[{ body := #[.call [1] 99 [.v 0]], term := .ret [.v 1] }] }]
    main := 0 }

private def _guard_16 (_ : Unit) : Bool :=
  match Lir.eval oobCallProg 10 [1] emptyMem 0, Lir.eval (Lir.Gc.compact [0] oobCallProg).1 10 [1] emptyMem 0 with
    | .stuck, .stuck => true
    | _, _ => false


/-- Compiled entry point for `tests-guards` (replaces elaboration-time `#guard`s). -/
def runChecks : IO (Nat × Nat) := do
  let r ← IxCCTests.GuardRunner.Runner.new "X86.ColdSplitTests"
  r.check "L119" (_guard_1 ())
  r.check "L152" (_guard_2 ())
  r.check "L159" (_guard_3 ())
  r.check "L172" (_guard_4 ())
  r.check "L240" (_guard_5 ())
  r.check "L246" (_guard_6 ())
  r.check "L247" (_guard_7 ())
  r.check "L248" (_guard_8 ())
  r.check "L249" (_guard_9 ())
  r.check "L252" (_guard_10 ())
  r.check "L257" (_guard_11 ())
  r.check "L263" (_guard_12 ())
  r.check "L271" (_guard_13 ())
  r.check "L276" (_guard_14 ())
  r.check "L299" (_guard_15 ())
  r.check "L321" (_guard_16 ())
  r.finish

end IxCCTests.X86.ColdSplitTests
