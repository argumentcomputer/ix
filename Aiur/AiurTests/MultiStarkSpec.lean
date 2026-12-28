import Aiur.MultiStarkSpec
import Aiur.Library.U32.Goldilocks
import Aiur.Modules.Frontend
import Aiur.Trace.Export

/-!
# Parity & Certificate Tests for `Aiur.MultiStarkSpec` and Depth/Activation Plans

Cross-checks:
1. Exact agreement between `Aiur.MultiStarkSpec.retune` and
   `crates/aiur/src/trace/stark/lookup_groups.rs` on all mixed-degree and
   quotient-preserving unit-test circuits.
2. Exact agreement between `Aiur.MultiStarkSpec.lowerFullSystem` and
   `crates/aiur/src/trace/stark.rs` (`Backend::statistics()` +
   `circuit.constraint_count` + `circuit.max_constraint_degree`) on the
   `crates/aiur/tests/fixtures/depth.ixa` program (verified symmetrically in
   `crates/aiur/src/trace/stark/tests/spec_parity.rs`).
3. Executable depth/activation checkers (`Trace.depthConfig`, `Physical.Prepared.checkDepthPlan`,
   `Grouping.checkPlanCertificate`, `Plan.checkWellFormedActivation`).
-/

namespace AiurMultiStarkSpecTests

open Aiur Aiur.MultiStarkSpec Aiur.Optimized

private abbrev GF := Library.U32.Goldilocks.F

private def linPush (col : Nat) : AirLookup GF :=
  AirLookup.push (.main 0) [.main col]

private def quadPush (col : Nat) : AirLookup GF :=
  AirLookup.push (.main 0) [.mul (.main col) (.main col)]

private def retuneSummary (mainWidth : Nat) (lookups : List (AirLookup GF))
    (blowup : Nat := 4) (extDeg : Nat := goldilocksExtDegree) : CompiledCircuit GF :=
  let inp : CircuitInput GF := {
    name := "synthetic"
    mainWidth := mainWidth
    constraints := []
    lookups := lookups
    lookupGroupSize := 1 }
  retune (compileCircuit inp extDeg) blowup extDeg

/-- Mirror of `lookup_groups.rs` (`retune_allows_quotient_four_and_balances_mixed_degree_lookups`
and the 11/28-linear-lookup test), at the shipped cubic extension (`D = 3`):
- 14 quadratic lookups at `blowup = 4` -> `group = 2, q = 4, s2 = 21`.
- `[lin, quad, lin]` at `blowup = 4` -> balanced packing puts `quad` in the
  trailing remainder chunk -> `group = 2, q = 2, s2 = 6` with reordered degrees
  `[(1, 1), (1, 1), (1, 2)]`.
- 11 linear lookups -> `group = 2, q = 2, s2 = 18`; 28 linear lookups -> `group = 4, q = 4, s2 = 21`. -/
private def checkMixedDegreeRetune : Bool :=
  let c0 := retuneSummary 4 ((List.range 14).map fun i => quadPush (1 + i % 3)) 4 3
  let c1 := retuneSummary 4 [linPush 1, quadPush 2, linPush 3] 4 3
  let c2 := retuneSummary 2 (List.replicate 11 (linPush 1)) 4 3
  let c3 := retuneSummary 2 (List.replicate 28 (linPush 1)) 4 3
  c0.lookupGroupSize == 2 && c0.quotientDegree == 4 && c0.stage2Width == 21 &&
    c0.constraintCount == 21 && c0.maxConstraintDegree == 5 &&
  c1.lookupGroupSize == 2 && c1.quotientDegree == 2 && c1.stage2Width == 6 &&
    c1.constraintCount == 6 && c1.maxConstraintDegree == 3 &&
    lookupDegrees c1.lookups == [(1, 1), (1, 1), (1, 2)] &&
  c2.lookupGroupSize == 2 && c2.quotientDegree == 2 && c2.stage2Width == 18 &&
    c2.constraintCount == 18 && c2.maxConstraintDegree == 3 &&
  c3.lookupGroupSize == 4 && c3.quotientDegree == 4 && c3.stage2Width == 21 &&
    c3.constraintCount == 21 && c3.maxConstraintDegree == 5

/-- Same source program as `Aiur/Examples/Depth.lean` (`crates/aiur/tests/fixtures/depth.ixa`):
its recursions double their argument toward a target, which is neither structural nor a
countdown, so no SCC is exempt from the depth word. -/
private def depthFixtureProgram : Modules.Program Nat := aiur_modules% "
module Depth {
  fn loop(x: Field) -> Field { loop(x) }
  fn even(x: Field) -> Field { match x { 4096 => 1, _ => odd(x * 2) } }
  fn odd(x: Field) -> Field { match x { 4096 => 0, _ => even(x * 2) } }
  fn fib(x: Field) -> Field { match x { 4096 => 0, 2048 => 1, _ => fib(x * 2) + fib(x * 4) } }
  fn run(x: Field) -> Field { even(x) + fib(x) }
  fn owned(x: Field) -> () { match x { 64 => (), _ => link(x * 2) } }
  fn link(x: Field) -> () { owned(x) }
  fn top(x: Field) -> Field { let _unit = owned(x); x + 1 }
}
"

/-- Recursion that needs no depth word (`Depth.Structural`), beside one that does:
`length` descends on the structure of its argument, `countdown` moves a field argument down
by a literal, and `doubling` does neither. -/
private def exemptProgram : Modules.Program Nat := aiur_modules% "
module Exempt {
  enum List { Nil, Cons(Field, &List) }
  fn length(p: &List) -> Field {
    match *p { List::Nil => 0, List::Cons(_, tail) => 1 + length(tail) }
  }
  fn countdown(n: Field) -> Field { match n { 0 => 0, _ => countdown(n - 1) + 2 } }
  fn doubling(x: Field) -> Field { match x { 64 => 0, _ => doubling(x * 2) + 1 } }
  fn run(n: Field) -> Field {
    length(&List::Cons(n, &List::Cons(n, &List::Nil))) + countdown(n) + doubling(n)
  }
}
"

/-- The planner gives structural and countdown recursion no depth word, keeps it for any other
recursion, and both halves of the depth certificate accept the result. -/
private def testExemptRecursion : IO Unit := do
  let prepared ← IO.ofExcept (Modules.prepare (exemptProgram.toField GF) ["Exempt::run"])
  let compiled ← IO.ofExcept prepared.compileOptimized
  let physical ← IO.ofExcept (Physical.prepare compiled.circuit.artifact)
  let program := compiled.circuit.inlined.program
  let rep := physical.representative
  let recursive := ["Exempt::length", "Exempt::countdown", "Exempt::doubling"]
  -- Before `Depth.Structural.plan` all three are recursive circuits with a depth word.
  let base := Depth.planPrepared physical (Trace.depthLimbs Library.U32.Goldilocks.modulus)
  for name in recursive do
    unless base.recursive (rep name) do
      throw (IO.userError s!"Depth.Structural: {name} is not recursive in the base depth plan")
  let (cfg, measures) ← IO.ofExcept
    (Trace.depthConfig Library.U32.Goldilocks.modulus program physical)
  unless Depth.Structural.certify cfg physical.system do
    throw (IO.userError "Depth.Structural.certify rejected the exempt plan")
  unless Depth.Structural.check cfg program rep measures do
    throw (IO.userError "Depth.Structural.check rejected the exempt plan")
  let depthSys := Depth.system cfg physical.system
  let inputWords (system : Circuit.System GF) (name : String) : Option Nat :=
    (system.findChip? name).map fun chip => (chip.inputs.flatMap WireValue.words).length
  for (name, exempt) in [("Exempt::length", true), ("Exempt::countdown", true),
      ("Exempt::doubling", false)] do
    let chip := rep name
    unless cfg.structural.contains chip == exempt && cfg.recursive chip == !exempt do
      throw (IO.userError s!"Depth.Structural: wrong depth word decision for {name}: structural {cfg.structural.contains chip}, recursive {cfg.recursive chip}")
    -- The depth word is one more input word of the compiled circuit.
    let some before := inputWords physical.system chip
      | throw (IO.userError s!"Depth.Structural: missing circuit {chip}")
    unless inputWords depthSys chip == some (if exempt then before else before + 1) do
      throw (IO.userError s!"Depth.Structural: wrong input width for {name}")
  -- Calls into an exempt circuit are plain; the call into `doubling` keeps its depth word.
  let runSlots := (cfg.plan (rep "Exempt::run")).slots
  unless runSlots.count .external == 1 && runSlots.all (fun kind => kind == .plain || kind == .external) do
    throw (IO.userError s!"Depth.Structural: unexpected slots in Exempt::run: {reprStr runSlots}")
  unless (measures.lookup "Exempt::length").map (·.measure) == some (.parts [0]) &&
      (measures.lookup "Exempt::countdown").map (·.measure) == some (.down 0) &&
      (measures.lookup "Exempt::doubling").isNone do
    throw (IO.userError s!"Depth.Structural: unexpected measures {reprStr measures}")
  -- Neither half accepts `doubling` as exempt, under either field measure.
  let forged : Depth.Config := { cfg with structural := rep "Exempt::doubling" :: cfg.structural }
  if Depth.Structural.certify forged physical.system then
    throw (IO.userError "Depth.Structural.certify accepted an exempt circuit with a depth word")
  let unword (entry : String × Depth.ChipPlan) : String × Depth.ChipPlan :=
    if entry.1 == rep "Exempt::doubling" then
      (entry.1, { recursive := false, slots := entry.2.slots.map fun _ => .plain }) else entry
  let plain : Depth.Config := { forged with plans := forged.plans.map unword }
  for measure in [Depth.Structural.Measure.down 0, .up 0, .parts [0]] do
    if Depth.Structural.check plain program rep (("Exempt::doubling", ⟨measure, 0⟩) :: measures) then
      throw (IO.userError s!"Depth.Structural.check accepted doubling under {reprStr measure}")
  IO.println "MultiStarkSpec Depth.Structural: structural and countdown recursion carry no depth word, doubling keeps it, forged exemptions rejected"

private def depthFixtureEntries : List String :=
  ["Depth::run", "Depth::fib", "Depth::loop", "Depth::top"]

/-- Extract `FixedMapMeta` from `Execution.Bytecode` exactly as
`crates/aiur/src/trace/stark/tables.rs` reads it. -/
private def fixedMapsOfBytecode [Field F] (bc : Execution.Bytecode F) : List FixedMapMeta :=
  let fnCount := bc.functions.length
  bc.maps.zipIdx.map fun (m, mi) =>
    let inTable := bc.tables[m.input]?.getD ⟨"", .tuple [], []⟩
    let inWidth := (inTable.rows.head?.map List.length).getD 0
    let outTable := bc.tables[m.output]?.getD ⟨"", .tuple [], []⟩
    let outWidth := (outTable.rows.head?.map List.length).getD 0
    { name := m.name
      callableId := fnCount + mi
      inputTableId := m.input
      outputTableId := m.output
      inputTableName := inTable.name
      rowCount := inTable.rows.length
      inputWidth := inWidth
      outputWidth := outWidth }

/-- Read a shared Lean/Rust parity table: `#` comment lines, then one
tab-separated row of ten fields per circuit. The same file is read by
`crates/aiur/src/trace/stark/tests/spec_parity.rs`, so neither side keeps its own copy. The test
binary runs from the repository root (CI) or from `Aiur/`. -/
def readParityTable (file : String) : IO (List CircuitSummary) := do
  let candidates : List System.FilePath :=
    [("crates/aiur/tests/fixtures" : System.FilePath) / file,
     ("../crates/aiur/tests/fixtures" : System.FilePath) / file]
  let some path ← candidates.findM? (·.pathExists)
    | throw (IO.userError s!"parity table {file} not found (run from the repository root)")
  let text ← IO.FS.readFile path
  let rows := (text.splitOn "\n").filter fun l => !l.trimAscii.toString.isEmpty && !l.startsWith "#"
  rows.mapM fun l => do
    let num (s : String) : IO Nat := match s.trimAscii.toString.toNat? with
      | some v => pure v
      | none => throw (IO.userError s!"bad field '{s}' in parity row: {l}")
    match l.splitOn "\t" with
    | [name, s1, s2, pw, ph, lk, gs, qd, cc, md] =>
      match ← [s1, s2, pw, ph, lk, gs, qd, cc, md].mapM num with
      | [a1, a2, a3, a4, a5, a6, a7, a8, a9] =>
        let summary : CircuitSummary :=
          { name := name, stage1Width := a1, stage2Width := a2, preprocessedWidth := a3,
            preprocessedHeight := a4, lookups := a5, lookupGroupSize := a6, quotientDegree := a7,
            constraintCount := a8, maxConstraintDegree := a9 }
        return summary
      | _ => throw (IO.userError s!"malformed parity row: {l}")
    | _ => throw (IO.userError s!"malformed parity row: {l}")

/-- File holding the expected `CircuitSummary` table for `depth.ixa` at `logBlowup = 1`,
`segmented = true`, Protocol v6 (`goldilocksExtDegree = 3`). -/
def depthParityTable : String := "depth_spec_parity.tsv"

/-- File holding the exact vectorized ROM circuit summaries for widths `[1, 3, 5, 13]` at
`blowup = 4`, `segmented = true`, Protocol v6. -/
def vectorizedRomParityTable : String := "vectorized_rom_spec_parity.tsv"

/-- Real Aiur module exercising `C2` cross-channel intra-chip compaction:
- `dispatch3`: 3 mutually-exclusive calls to distinct channels (`f1`, `f2`, `f3`)
  -> compacts `3 → 1` slot in a 1-member group!
- `dispatch2`: 2 mutually-exclusive deg-1 calls (`f1`, `f2`) -> guarded by the
  `retune` `g=4→2` threshold (`≥ 3`), stays `2` deg-1 slots!
- `dispatch2_quad`: 2 mutually-exclusive calls with a deg-2 arg (`f1(x * x)`)
  -> `hadDeg2` allows `2 → 1` compaction! -/
private def compactTestProgram : Modules.Program Nat := aiur_modules% "
module CompactTest {
  fn f1(x: Field) -> Field { x + 1 }
  fn f2(x: Field) -> Field { x + 2 }
  fn f3(x: Field) -> Field { x + 3 }
  fn dispatch3(tag: Field, x: Field) -> Field {
    match tag {
      0 => f1(x),
      1 => f2(x),
      _ => f3(x),
    }
  }
  fn dispatch2(tag: Field, x: Field) -> Field {
    match tag {
      0 => f1(x),
      _ => f2(x),
    }
  }
  fn dispatch2_quad(tag: Field, x: Field) -> Field {
    match tag {
      0 => f1(x),
      1 => f1(x + 1),
      _ => f2(x),
    }
  }
}
"

private def testC7AndC2 : IO Unit := do
  -- 1. `C7a`: Per-member slot sorting aligns deg-2 lookups instead of smearing across deg-1 slots.
  -- `enable := .var 0` places `var 0` in `privateCols`, so `.var 0` stays degree 1 while
  -- `.mul (.var 0) (.var 1)` stays degree 2 (no lifting).
  let deg1Send (ch : String) : Circuit.Send GF :=
    { enable := .var 0, channel := ch, args := [.field (.var 0)], result := .field 0 }
  let deg2Send (ch : String) : Circuit.Send GF :=
    { enable := .var 0, channel := ch, args := [.field (.mul (.var 0) (.var 1))], result := .field 0 }
  let chipA : Circuit.Chip GF := {
    name := "c7a_a", numVars := 2
    inputs := [.field 0, .field 1], output := .field (.var 0)
    constraints := [], sends := [deg1Send "h1", deg2Send "h2"], memory := [] }
  let chipB : Circuit.Chip GF := {
    name := "c7a_b", numVars := 2
    inputs := [.field 0, .field 1], output := .field (.var 0)
    constraints := [], sends := [deg2Send "h2", deg1Send "h1"], memory := [] }
  let c7aId : String → Except String Nat
    | "c7a_a" => .ok 0
    | "c7a_b" => .ok 1
    | "h1" => .ok 2
    | "h2" => .ok 3
    | s => .error s!"unknown {s}"
  let unsorted ← IO.ofExcept (Grouping.compile "c7a_unsorted" c7aId [chipA, chipB] false false)
  let sorted ← IO.ofExcept (Grouping.compile "c7a_sorted" c7aId [chipA, chipB] true false)
  let countDeg2 (l : Grouping.Layout GF) : Nat :=
    l.sends.countP fun s => (s.args.foldl (fun acc p => max acc p.degree) 0) ≥ 2
  unless countDeg2 unsorted.layout == 2 && countDeg2 sorted.layout == 1 do
    throw (IO.userError s!"C7a: expected deg-2 slots 2 → 1, got {countDeg2 unsorted.layout} → {countDeg2 sorted.layout}")

  -- 2. `C7b`: Relaxing constraint cap 3 → 5 on q=4 groups reduces width while keeping q ≤ 4.
  let cubicChip (nm : String) (numSends : Nat) : Circuit.Chip GF := {
    name := nm, numVars := 4
    inputs := [.field 0, .field 1, .field 2], output := .field (.var 3)
    constraints := [.mul (.var 0) (.mul (.var 1) (.var 2))]
    sends := (List.range numSends).map fun _ =>
      { enable := .const 1, channel := "h1", args := [.field (.var 0)], result := .field 3 }
    memory := [] }
  let c7bId : String → Except String Nat
    | "c7b_a" => .ok 0
    | "c7b_b" => .ok 1
    | "h1" => .ok 2
    | s => .error s!"unknown {s}"
  let c7bSources := [cubicChip "c7b_a" 20, cubicChip "c7b_b" 20]
  let cap3 ← IO.ofExcept (Grouping.compile "c7b_cap3" c7bId c7bSources true false (some 3))
  let autoQ4 ← IO.ofExcept (Grouping.compile "c7b_auto" c7bId c7bSources true false none)
  let maxDegAuto := autoQ4.layout.constraints.foldl (fun acc p => max acc p.degree) 0
  unless autoQ4.layout.width < cap3.layout.width && maxDegAuto ≤ 5 &&
      quotientDegreeFromMax maxDegAuto ≤ 4 do
    throw (IO.userError s!"C7b: expected width {autoQ4.layout.width} < {cap3.layout.width}, maxDeg={maxDegAuto}")
  -- Small q=2 group stays at cap=3 (maxDeg ≤ 3, q ≤ 2).
  let smallSources := [cubicChip "c7b_a" 1, cubicChip "c7b_b" 1]
  let autoSmall ← IO.ofExcept (Grouping.compile "c7b_small" c7bId smallSources true false none)
  let maxDegSmall := autoSmall.layout.constraints.foldl (fun acc p => max acc p.degree) 0
  unless maxDegSmall ≤ 3 do
    throw (IO.userError s!"C7b: small q=2 group exceeded degree 3 (got {maxDegSmall})")

  -- Sources with raw constraint degree 4 or 5 fall back to cap=5 when `maxDegree ≥ 5`,
  -- while explicit `some 3` or `maxDegree = 3` continues to reject them.
  let quarticChip (nm : String) : Circuit.Chip GF := {
    name := nm, numVars := 5
    inputs := [.field 0, .field 1, .field 2, .field 3], output := .field (.var 4)
    constraints := [.mul (.var 0) (.mul (.var 1) (.mul (.var 2) (.var 3)))]
    sends := [{ enable := .const 1, channel := "h1", args := [.field (.var 0)], result := .field 4 }]
    memory := [] }
  let quinticChip (nm : String) : Circuit.Chip GF := {
    name := nm, numVars := 6
    inputs := [.field 0, .field 1, .field 2, .field 3, .field 4], output := .field (.var 5)
    constraints := [.mul (.var 0) (.mul (.var 1) (.mul (.var 2) (.mul (.var 3) (.var 4))))]
    sends := [{ enable := .const 1, channel := "h1", args := [.field (.var 0)], result := .field 5 }]
    memory := [] }
  let deg4Sources := [quarticChip "c7b_a", quarticChip "c7b_b"]
  let deg5Sources := [quinticChip "c7b_a", quinticChip "c7b_b"]
  let autoDeg4 ← IO.ofExcept (Grouping.compile "c7b_deg4_auto" c7bId deg4Sources true false none)
  let maxDeg4 := autoDeg4.layout.constraints.foldl (fun acc p => max acc p.degree) 0
  unless maxDeg4 ≥ 4 && maxDeg4 ≤ 5 && quotientDegreeFromMax maxDeg4 == 4 do
    throw (IO.userError s!"C7b deg4 fallback: unexpected maxDeg={maxDeg4}")
  let autoDeg5 ← IO.ofExcept (Grouping.compile "c7b_deg5_auto" c7bId deg5Sources true false none)
  let maxDeg5 := autoDeg5.layout.constraints.foldl (fun acc p => max acc p.degree) 0
  unless maxDeg5 == 5 && quotientDegreeFromMax maxDeg5 == 4 do
    throw (IO.userError s!"C7b deg5 fallback: unexpected maxDeg={maxDeg5}")
  match Grouping.compile "c7b_deg4_cap3" c7bId deg4Sources true false (some 3) with
  | .ok _ => throw (IO.userError "C7b deg4: explicit cap=3 unexpectedly succeeded")
  | .error _ => pure ()
  match Grouping.compile "c7b_deg4_max3" c7bId deg4Sources true false none 3 with
  | .ok _ => throw (IO.userError "C7b deg4: maxDegree=3 unexpectedly succeeded")
  | .error _ => pure ()

  -- 3. `C2`: Real Aiur program — 1-member group + cross-channel compaction + retune guard + negative check.
  let c2Src := compactTestProgram.toField GF
  let c2Prep ← IO.ofExcept (Modules.prepare c2Src
    ["CompactTest::dispatch3", "CompactTest::dispatch2", "CompactTest::dispatch2_quad"])
  let c2Exp ← IO.ofExcept c2Prep.exportExecution
  let c2Comp ← IO.ofExcept c2Prep.compileOptimized
  let c2Phys ← IO.ofExcept (Physical.prepare c2Comp.circuit.artifact)
  let c2Callables := c2Exp.bytecode.functions.map (·.name) ++ c2Exp.bytecode.maps.map (·.name)
  let c2Id : String → Except String Nat := fun name =>
    if c2Callables.contains name then pure (c2Callables.idxOf name)
    else throw s!"unknown callable {name}"
  let findChip (nm : String) : IO (Circuit.Chip GF) :=
    match c2Phys.system.findChip? nm with
    | some c => pure c
    | none => throw (IO.userError s!"missing chip {nm}")
  let d3Chip ← findChip "CompactTest::dispatch3"
  let d2Chip ← findChip "CompactTest::dispatch2"
  let d2qChip ← findChip "CompactTest::dispatch2_quad"

  let d3NoCompact ← IO.ofExcept (Grouping.compile "d3_plain" c2Id [d3Chip] true false)
  let d3Compact ← IO.ofExcept (Grouping.compile "d3_compact" c2Id [d3Chip] true true)
  unless d3NoCompact.layout.sends.length == 3 && d3Compact.layout.sends.length == 1 do
    throw (IO.userError s!"C2 dispatch3: expected sends 3 → 1, got {d3NoCompact.layout.sends.length} → {d3Compact.layout.sends.length}")
  -- U4c: 1-member group skips dummy `s_0` arg multiplication on receive, uncompacted sends, and C2 buckets.
  let maxPolyDeg (ps : List (Optimized.Polynomial GF)) : Nat :=
    ps.foldl (fun acc p => max acc p.degree) 0
  unless maxPolyDeg d3Compact.layout.receive ≤ 1 &&
      d3Compact.layout.sends.all (fun s => maxPolyDeg s.args ≤ 2) &&
      d3Compact.layout.width == d3Chip.numVars + 1 do
    throw (IO.userError s!"U4c dispatch3: unexpected singleton deg/width (recvDeg={maxPolyDeg d3Compact.layout.receive}, width={d3Compact.layout.width}, srcVars={d3Chip.numVars})")

  let d2Compact ← IO.ofExcept (Grouping.compile "d2_compact" c2Id [d2Chip] true true)
  unless d2Compact.layout.sends.length == 2 do
    throw (IO.userError s!"C2 dispatch2 retune guard: expected 2 deg-1 slots preserved, got {d2Compact.layout.sends.length}")
  unless maxPolyDeg d2Compact.layout.receive ≤ 1 &&
      d2Compact.layout.sends.all (fun s => maxPolyDeg s.args ≤ 1) do
    throw (IO.userError s!"U4c dispatch2: singleton uncompacted sends/receive poisoned above degree 1")

  let d2qNoCompact ← IO.ofExcept (Grouping.compile "d2q_plain" c2Id [d2qChip] true false)
  let d2qCompact ← IO.ofExcept (Grouping.compile "d2q_compact" c2Id [d2qChip] true true)
  unless d2qNoCompact.layout.sends.length == 2 && d2qCompact.layout.sends.length == 1 do
    throw (IO.userError s!"C2 dispatch2_quad: expected sends 2 → 1, got {d2qNoCompact.layout.sends.length} → {d2qCompact.layout.sends.length}")

  -- Negative tamper test: stripping exclusion constraints from `d3Chip` must be rejected by `certify`.
  let strippedOrigin : Circuit.Chip GF := { d3Chip with constraints := [] }
  let tamperedLayout : Grouping.Layout GF :=
    { d3Compact.layout with members := d3Compact.layout.members.map fun m => { m with origin := strippedOrigin } }
  match Grouping.certify [strippedOrigin] c2Id tamperedLayout with
  | .ok _ => throw (IO.userError "C2 negative test: certify accepted compacted slot without exclusion constraints")
  | .error _ => pure ()
  -- Negative tamper test: perturbing a compacted slot word must be rejected by `certify`.
  let badWordLayout : Grouping.Layout GF :=
    { d3Compact.layout with
      sends := d3Compact.layout.sends.map fun s =>
        { s with args := s.args.take 2 ++ [.add (Grouping.word s.args 2) (.const 1)] ++ s.args.drop 3 } }
  match Grouping.certify [d3Chip] c2Id badWordLayout with
  | .ok _ => throw (IO.userError "C2 negative test: certify accepted tampered compacted slot argument")
  | .error _ => pure ()
  IO.println s!"MultiStarkSpec C7+C2: C7a deg2 2→1, C7b width {cap3.layout.width}→{autoQ4.layout.width} (maxDeg={maxDegAuto}), C2 dispatch3 3→1, dispatch2 guard=2, dispatch2_quad 2→1, negative checks rejected"

private def testSharedBoolPool : IO Unit := do
  -- Positive control 1 (cap=3): 4 multi-branch members with direct boolean enables,
  -- positive boolean sums, multi-term complement `1 - b1 - b2 - b3`, and degree-2
  -- lookup argument `x * y`. All boolean enables and lifted degree-2 arguments must
  -- share pools (`m.privateCols.length == 1` selector-only, `m.writes.isEmpty`).
  let mkBranchChip (withDeg2En : Bool) (nm : String) : Circuit.Chip GF := {
    name := nm, numVars := 7
    inputs := [.field 0, .field 4], output := .field (.var 5)
    constraints := [
      .mul (.var 1) (.sub (.var 1) (.const 1)),
      .mul (.var 2) (.sub (.var 2) (.const 1)),
      .mul (.var 3) (.sub (.var 3) (.const 1)),
      .mul (.var 6) (.sub (.var 6) (.const 1)),
      .mul (.var 1) (.var 2),
      .mul (.var 1) (.var 3),
      .mul (.var 2) (.var 3)
    ]
    sends := [
      { enable := .var 1, channel := "h1", args := [.field (.mul (.var 0) (.var 4))], result := .field 5 },
      { enable := .add (.var 2) (.var 3), channel := "h2", args := [.field (.var 0)], result := .field 5 },
      { enable := .sub (.const 1) (.add (.var 1) (.add (.var 2) (.var 3))),
        channel := "h3", args := [.field (.var 4)], result := .field 5 }
    ] ++ (if withDeg2En then
      [{ enable := .mul (.var 1) (.var 6), channel := "h4", args := [.field (.var 0)], result := .field 5 }]
    else [])
    memory := [] }
  let sbSources := ["sb_0", "sb_1", "sb_2", "sb_3"].map (mkBranchChip false)
  let sbId : String → Except String Nat
    | "sb_0" => .ok 0 | "sb_1" => .ok 1 | "sb_2" => .ok 2 | "sb_3" => .ok 3
    | "h1" => .ok 4 | "h2" => .ok 5 | "h3" => .ok 6 | "h4" => .ok 7
    | s => .error s!"unknown {s}"
  let checked ← IO.ofExcept (Grouping.compile "shared_bool_pool" sbId sbSources true false)
  let layout := checked.layout
  unless layout.sharedBoolCols.length == 4 &&
      layout.members.all (fun m => m.privateCols.length == 1 && m.writes.isEmpty && !m.sharedWrites.isEmpty) &&
      layout.width ≤ 14 do
    let privs := layout.members.map (·.privateCols.length)
    throw (IO.userError s!"sharedBoolPool: expected selector-only privCols & compact width ≤ 14, got width={layout.width}, sharedBoolCols={layout.sharedBoolCols.length}, privLens={reprStr privs}")
  -- Positive control 2 (cap=5): degree-2 proven-boolean enable `b1 * z` also stays
  -- selector-only via `sharedBoolCols` + `sharedWrites`.
  let sbDeg2Sources := ["sb_0", "sb_1", "sb_2", "sb_3"].map (mkBranchChip true)
  let checkedDeg2 ← IO.ofExcept (Grouping.compile "shared_bool_pool_deg2" sbId sbDeg2Sources true false (some 5))
  unless checkedDeg2.layout.sharedBoolCols.length == 5 &&
      checkedDeg2.layout.members.all (fun m => m.privateCols.length == 1 && m.writes.isEmpty) do
    let privs := checkedDeg2.layout.members.map (·.privateCols.length)
    throw (IO.userError s!"sharedBoolPool deg2: expected selector-only privCols, got sharedBoolCols={checkedDeg2.layout.sharedBoolCols.length}, privLens={reprStr privs}")
  -- Adversarial negative control 1: placing a non-boolean data column (`x`) into
  -- `sharedBoolCols` must be rejected fail-closed by `Grouping.certify`.
  let xCol := match layout.members with
    | m :: _ => m.columns[0]?.getD 0
    | [] => 0
  let badBoolLayout : Grouping.Layout GF :=
    { layout with sharedBoolCols := xCol :: layout.sharedBoolCols }
  match Grouping.certify sbSources sbId badBoolLayout with
  | .ok _ => throw (IO.userError "sharedBoolPool negative test 1: certify accepted non-boolean column in sharedBoolCols")
  | .error _ => pure ()
  -- Adversarial negative control 2: tampering with a `sharedWrites` RHS expression
  -- must be rejected fail-closed by `Grouping.certify`.
  let badWriteLayout : Grouping.Layout GF :=
    { layout with
      members := match layout.members with
        | m :: ms =>
            { m with sharedWrites := m.sharedWrites.map fun (c, p) => (c, .add p (.const 1)) } :: ms
        | [] => [] }
  match Grouping.certify sbSources sbId badWriteLayout with
  | .ok _ => throw (IO.userError "sharedBoolPool negative test 2: certify accepted tampered sharedWrites")
  | .error _ => pure ()
  IO.println s!"MultiStarkSpec sharedBoolPool: cap3 width={layout.width} (sharedBoolCols={layout.sharedBoolCols.length}), cap5 deg2 width={checkedDeg2.layout.width} (sharedBoolCols={checkedDeg2.layout.sharedBoolCols.length}), privCols=1/member, negative checks rejected"

def testVectorizedRom : IO Unit := do
  let widths := [1, 3, 5, 13]
  let vecSummaries :=
    (lowerVectorizedRomCircuits (F := GF) widths true).map fun inp =>
      (retune (compileCircuit inp) 4).summary
  let expectedRom ← readParityTable vectorizedRomParityTable
  unless vecSummaries == expectedRom do
    throw (IO.userError s!"vectorized ROM parity mismatch!\nactual:\n{reprStr vecSummaries}\nexpected:\n{reprStr expectedRom}")
  let scalarRom3 := (retune (compileCircuit (lowerScalarRomCircuit (F := GF) 3 true)) 4).summary
  let vecRom3 := (retune (compileCircuit (lowerVectorizedRomCircuit (F := GF) 3 true)) 4).summary
  -- Compare total committed cells per 8 `<ROM:3>` entries (main + stage2 + quotient*ext).
  let ext := goldilocksExtDegree
  let scalarCells8 := (scalarRom3.stage1Width + scalarRom3.stage2Width + scalarRom3.quotientDegree * ext) * 8
  let vecCells8 := (vecRom3.stage1Width + vecRom3.stage2Width + vecRom3.quotientDegree * ext) * 1
  -- Same counts as `vectorized_rom_matches_lean_multistark_spec_and_cuts_rom3_cells` (Rust).
  unless scalarCells8 == 144 && vecCells8 == 62 do
    throw (IO.userError s!"<ROM:3> cell delta mismatch: scalar={scalarCells8}, vec={vecCells8}")
  IO.println s!"MultiStarkSpec: vectorized ROM [1,3,5,13] matches spec, <ROM:3> cells/8-entries {scalarCells8}→{vecCells8} (-3 max_log)"

def run : IO Unit := do
  unless checkMixedDegreeRetune do
    throw (IO.userError "AiurMultiStarkSpecTests.checkMixedDegreeRetune failed")
  testC7AndC2
  testSharedBoolPool
  testVectorizedRom
  testExemptRecursion
  let source := depthFixtureProgram.toField GF
  let prepared ← IO.ofExcept (Modules.prepare source depthFixtureEntries)
  let exported ← IO.ofExcept prepared.exportExecution
  let compiled ← IO.ofExcept prepared.compileOptimized
  let artifact := compiled.circuit.artifact
  let physical ← IO.ofExcept (Physical.prepare artifact)
  let program := compiled.circuit.inlined.program
  let (cfg, measures) ← IO.ofExcept
    (Trace.depthConfig Library.U32.Goldilocks.modulus program physical)
  let bytecode := Trace.depthBytecode cfg exported.bytecode
  let depthSys := Depth.system cfg physical.system
  let callableNames := bytecode.functions.map (·.name) ++ bytecode.maps.map (·.name)
  let idFn : String → Except String Nat := fun name =>
    if callableNames.contains name then pure (callableNames.idxOf name)
    else throw s!"unknown callable {name}"
  let plan ← IO.ofExcept (Grouping.preparePlan depthSys idFn [])
  unless physical.checkDepthPlan program cfg measures plan do
    throw (IO.userError "Physical.Prepared.checkDepthPlan rejected depth fixture plan")
  unless plan.checkWellFormedActivation do
    throw (IO.userError "Plan.checkWellFormedActivation rejected depth fixture plan")
  let callableId (name : String) : Nat := callableNames.idxOf name
  let fixedMaps := fixedMapsOfBytecode bytecode
  let lowered := lowerFullSystem callableId plan fixedMaps [] 1 true
  let summaries := lowered.map CompiledCircuit.summary
  let expectedDepth ← readParityTable depthParityTable
  unless summaries == expectedDepth do
    throw (IO.userError s!"depth.ixa parity mismatch!\nactual:\n{reprStr summaries}\nexpected:\n{reprStr expectedDepth}")
  -- Also test a grouped layout (`even` + `odd`) through `lowerFullSystem` and `checkDepthPlan`.
  let groupChips := depthSys.chips.filter fun c => c.name == "Depth::even" || c.name == "Depth::odd"
  let checkedGroup ← IO.ofExcept (Grouping.compile "even_odd" idFn groupChips)
  let groupedPlan ← IO.ofExcept (Grouping.preparePlan depthSys idFn [⟨groupChips, checkedGroup⟩])
  unless physical.checkDepthPlan program cfg measures groupedPlan do
    throw (IO.userError "Physical.Prepared.checkDepthPlan rejected grouped plan")
  let groupedLowered := lowerFullSystem callableId groupedPlan fixedMaps [] 1 true
  let some eo := groupedLowered.find? (·.name == "even_odd")
    | throw (IO.userError "missing grouped even_odd circuit")
  unless eo.mainWidth == checkedGroup.layout.width + 1 && eo.lookups.length == 1 + checkedGroup.layout.sends.length do
    throw (IO.userError "grouped even_odd width/lookup count mismatch")
  -- Verify `lowerFullSystem` defaults to `RomLayout.vectorized` and supports `.scalar` explicitly.
  let romWidths := [1, 3, 5, 13]
  let vecFull := lowerFullSystem callableId plan fixedMaps romWidths 2 true
  let vecRomTail := (vecFull.drop (vecFull.length - romWidths.length)).map CompiledCircuit.summary
  let expectedRom ← readParityTable vectorizedRomParityTable
  unless vecRomTail == expectedRom do
    throw (IO.userError s!"lowerFullSystem default RomLayout.vectorized mismatch:\nactual:\n{reprStr vecRomTail}\nexpected:\n{reprStr expectedRom}")
  let scalarFull := lowerFullSystem callableId plan fixedMaps romWidths 2 true (romLayout := .scalar)
  let scalarRomTail := scalarFull.drop (scalarFull.length - romWidths.length)
  unless scalarRomTail.map (·.mainWidth) == romWidths.map (· + 3) do
    throw (IO.userError s!"lowerFullSystem RomLayout.scalar width mismatch: {reprStr (scalarRomTail.map (·.mainWidth))}")
  IO.println s!"MultiStarkSpec: verified retune + depth.ixa ({summaries.length} circuits) + grouped plan + vectorized/scalar ROM lowering + depth/activation certificates"

end AiurMultiStarkSpecTests
