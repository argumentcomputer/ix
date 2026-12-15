import IxCCTests.Pipeline.Rc.Support

set_option autoImplicit false
namespace IxCCTests.Pipeline.Rc.Counters
open IxCC

/-- Attempts and successful executed events are separate. Free events are
observed at individual successful dec transitions, including cascading frees. -/
structure Counts where
  steps : Nat := 0
  charges : Nat := 0
  allocAttempts : Nat := 0
  allocCalls : Nat := 0
  allocations : Nat := 0
  incAttempts : Nat := 0
  incCalls : Nat := 0
  incUnits : Nat := 0
  dynamicIncUnits : Nat := 0
  decAttempts : Nat := 0
  decCalls : Nat := 0
  resetAttempts : Nat := 0
  resetCalls : Nat := 0
  resetUnique : Nat := 0
  reuseAttempts : Nat := 0
  reuseCalls : Nat := 0
  reuseInPlace : Nat := 0
  reuseFresh : Nat := 0
  frees : Nat := 0
  live : Nat := 0
  peakLive : Nat := 0
  deriving BEq, Repr

def liveCells (H : Own.Heap) : Nat :=
  H.cells.foldl (fun n cell => match cell with | .live .. => n + 1 | .dead => n) 0

def heapOf : Cfg.State → Own.Heap
  | .call _ _ _ H | .run _ _ H | .ret _ _ H => H

inductive Event where
  | alloc
  | inc (value : Own.RVal) (n : Nat)
  | dec
  | reset
  | reuse
  | other

/-- The actual instruction and decoded marker determine the candidate event.
Success is credited only after the production step returns a next state. -/
def event (P : Cfg.Rc.Program) : Cfg.State → Event
  | .run fr _ _ =>
    match fr.rest with
    | i :: _ =>
      if Cfg.Rc.reserved P.base.size i then
        match Cfg.Rc.decode P.base.size i with
        | some (_, .inc x n) => .inc ((fr.env.get? x).getD .erased) n
        | some (_, .dec _) => .dec
        | none => .other
      else if Cfg.Rc.isReuseOp P.base.size i then
        match Cfg.Rc.decodeReset P.base.size i, Cfg.Rc.decodeReuse P.base.size i with
        | some _, none => .reset
        | none, some _ => .reuse
        | _, _ => .other
      else match i with
        | .bind _ (.alloc ..) => .alloc
        | _ => .other
    | [] => .other
  | _ => .other

def attempt (e : Event) (c : Counts) : Counts :=
  match e with
  | .alloc => { c with allocAttempts := c.allocAttempts + 1 }
  | .inc .. => { c with incAttempts := c.incAttempts + 1 }
  | .dec => { c with decAttempts := c.decAttempts + 1 }
  | .reset => { c with resetAttempts := c.resetAttempts + 1 }
  | .reuse => { c with reuseAttempts := c.reuseAttempts + 1 }
  | .other => c

/-- Each pair is one actual dec's before/after cell. Only a count decrease,
a final free, or an unchanged cell is allowed; body mutation is rejected. -/
def decCell (before after : Own.Cell) : Option Nat :=
  if before == after then some 0 else
  match before, after with
  | .live n .dyn _, .dead => if n > 0 then some 1 else none
  | .live n .dyn b, .live m .dyn b' => if b == b' && 0 < m && m < n then some 0 else none
  | _, _ => none

/-- Classify one existing-cell delta during a `reset`: unchanged, dead-field/shared-root/recycled
`dec` (returning `freed`), or live-field `inc` on shared fallback (returning `dynIncs`). -/
def resetCell (before after : Own.Cell) : Option (Nat × Nat) :=
  if before == after then some (0, 0) else
  match before, after with
  | .live n .dyn _, .dead => if n > 0 then some (1, 0) else none
  | .live n .dyn b, .live m .dyn b' =>
    if b == b' && 0 < m && m < n then some (0, 0)
    else if b == b' && n > 0 && m > n then some (0, m - n)
    else none
  | _, _ => none

def completed (e : Event) (before after : Own.Heap) (c : Counts) : Except String Counts := do
  let mut c := c
  match e with
  | .alloc =>
    unless before.size ≤ after.size && after.size ≤ before.size + 1 &&
        after.cells.extract 0 before.size == before.cells do
      throw "allocation transition changed an existing cell or appended more than one"
    let newCells := after.cells.extract before.size after.size
    unless newCells.all (fun cell => match cell with | .live 1 .dyn _ => true | _ => false) do
      throw "allocation transition did not append a fresh unique dynamic cell"
    c := { c with
      allocCalls := c.allocCalls + 1
      allocations := c.allocations + after.size - before.size }
  | .inc value n =>
    unless Own.Rc.inc before value n == some after do
      throw "successful inc did not match the executed marker value/multiplicity"
    let dynamic := match value with
      | .loc loc => match before.cell? loc with | some (.live _ .dyn _) => n | _ => 0
      | _ => 0
    c := { c with
      incCalls := c.incCalls + 1
      incUnits := c.incUnits + n
      dynamicIncUnits := c.dynamicIncUnits + dynamic }
  | .dec =>
    unless before.size == after.size do throw "dec transition also allocated"
    let mut freed := 0
    for (a, b) in before.cells.toList.zip after.cells.toList do
      let some count := decCell a b | throw "dec changed a body, revived a cell, or increased a count"
      freed := freed + count
    c := { c with decCalls := c.decCalls + 1, frees := c.frees + freed }
  | .reset =>
    unless before.size ≤ after.size && after.size ≤ before.size + 1 do
      throw "reset transition changed heap size by more than one"
    let shellAppended := after.size - before.size
    if shellAppended == 1 then
      let newCells := after.cells.extract before.size after.size
      unless newCells.all (fun cell => match cell with
          | .live 1 .dyn b => b.fields.all (fun v => v == .erased)
          | _ => false) do
        throw "reset unique transition did not append a fresh reset shell"
    let mut freed := 0
    let mut dynIncs := 0
    for (a, b) in before.cells.toList.zip (after.cells.extract 0 before.size).toList do
      let some (f, incN) := resetCell a b
        | throw "reset performed an invalid cell transition"
      freed := freed + f
      dynIncs := dynIncs + incN
    if shellAppended == 1 then
      unless freed ≥ 1 && dynIncs == 0 do
        throw "reset unique transition did not retire the unique cell or performed unexpected incs"
    c := { c with
      resetCalls := c.resetCalls + 1
      resetUnique := c.resetUnique + shellAppended
      allocations := c.allocations + shellAppended
      frees := c.frees + freed
      incUnits := c.incUnits + dynIncs
      dynamicIncUnits := c.dynamicIncUnits + dynIncs }
  | .reuse =>
    unless after.size == before.size + 1 do
      throw "reuse transition did not append exactly one cell"
    let newCells := after.cells.extract before.size after.size
    unless newCells.all (fun cell => match cell with | .live 1 .dyn _ => true | _ => false) do
      throw "reuse transition did not produce a fresh unique dynamic cell"
    let mut recycled := 0
    for (a, b) in before.cells.toList.zip (after.cells.extract 0 before.size).toList do
      if a != b then
        match a, b with
        | .live 1 .dyn _, .dead => recycled := recycled + 1
        | _, _ => throw "reuse transition mutated a non-unique or non-recycled existing cell"
    unless recycled ≤ 1 do throw "reuse transition recycled more than one cell"
    c := { c with
      reuseCalls := c.reuseCalls + 1
      reuseInPlace := c.reuseInPlace + recycled
      reuseFresh := c.reuseFresh + (1 - recycled)
      allocations := c.allocations + 1
      frees := c.frees + recycled }
  | .other => unless before == after do throw "unclassified instruction changed the heap"
  let live := liveCells after
  return { c with steps := c.steps + 1, live, peakLive := max c.peakLive live }

/-- Same fuel/clock transitions as Sem.runClocked; production Rc.step is the
only evaluator. The Except layer detects invalid instrumentation assumptions. -/
def loop (P : Cfg.Rc.Program) : (fuel k : Nat) → Cfg.State → Counts →
    Except String (Sem.Result (Own.RVal × Own.Heap) × Counts)
  | 0, _, _, c => pure (.timeout, c)
  | fuel + 1, k, state, c => do
    let e := event P state
    let c := attempt e c
    match Cfg.Rc.step P state with
    | .next next false =>
      loop P fuel k next (← completed e (heapOf state) (heapOf next) c)
    | .next next true =>
      match k with
      | 0 => pure (.timeout, { c with steps := c.steps + 1 })
      | k + 1 =>
        let c ← completed e (heapOf state) (heapOf next) c
        loop P fuel k next { c with charges := c.charges + 1 }
    | .done value => pure (.ok value, { c with steps := c.steps + 1 })
    | .fail r => pure (.resource r, { c with steps := c.steps + 1 })
    | .trap => pure (.trap, { c with steps := c.steps + 1 })
    | .stuck => pure (.stuck, { c with steps := c.steps + 1 })

def runCounted (P : Cfg.Rc.Program) (k root : Nat) (args : List Own.RVal) :
    Except String (Sem.Result (Own.RVal × Own.Heap) × Counts) :=
  loop P (Cfg.fuelFor P.base k) k (.call root args [] {}) {}

def countsLine (name : String) (n seed : Nat) (c : Counts) : String :=
  s!"{name}\t{n}\t{seed}\t{c.steps}\t{c.charges}\t{c.allocAttempts}\t{c.allocCalls}\t{c.allocations}\t{c.incAttempts}\t{c.incCalls}\t{c.incUnits}\t{c.dynamicIncUnits}\t{c.decAttempts}\t{c.decCalls}\t{c.frees}\t{c.live}\t{c.peakLive}"

def controls : IO Unit := do
  -- Independent literal cell-pair oracles for event classification.
  let body : Own.Body := { ctor := default, fields := [] }
  check "counter records a free" (decCell (.live 1 .dyn body) .dead == some 1)
  check "counter distinguishes decrement from free" (decCell (.live 2 .dyn body) (.live 1 .dyn body) == some 0)
  check "counter rejects revival" (decCell .dead (.live 1 .dyn body) == none)
  check "counter rejects count increase" (decCell (.live 1 .dyn body) (.live 2 .dyn body) == none)
  check "counter rejects static free" (decCell (.live 1 .static body) .dead == none)

/-- A match arm whose constructor is not chosen costs nothing in the compiled
code: on the committed fixture `phase2-closures/sparse`, under plain RC, the
Cfg machine's steps of each root at `b = 1` (its arm, `n` steps of work, not
taken; Lean's sparse casesOn, a `lazy` row) are the same at `n = 10` and
`n = 100000`, while at `b = 0` (taken) they grow with `n`. -/
def sparseSteps : IO Unit := do
  let dir : System.FilePath := "fixtures/corpus/phase2-closures"
  let bytes ← IO.FS.readBinFile (dir / "sparse.ixe")
  let eqs ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile (dir / "sparse.equations.json")))
  for root in ["Sparse.minS", "Sparse.minO", "Sparse.minE", "Sparse.minN"] do
    let input ← IO.ofExcept ((Recheck.ingress bytes eqs [root]).mapError (·.message))
    let cfg : Recheck.Config := { names := [root] }
    let (written, _) ← IO.ofExcept ((Recheck.RcReplay.produce cfg input).mapError (·.message))
    let cert ← IO.ofExcept (Recheck.RcReplay.Cert.ofBytes written.toBytes)
    let artifact ← IO.ofExcept ((Recheck.RcReplay.runUnified cfg input.program cert).mapError (·.message))
    let P := artifact.front.cfg
    let some r := P.base.exports.head? | throw (IO.userError s!"{root}: no export")
    let mut steps : List Nat := []
    for (b, n, value) in [(1, 10, 1), (1, 100000, 1), (0, 10, 10), (0, 1000, 1000)] do
      let args := [Own.RVal.lit (.nat b), .lit (.nat n)]
      let (result, c) ← IO.ofExcept (← IO.lazyPure fun _ => runCounted P clock r args)
      let obs ← observation s!"{root} {b} {n}" (fun (v, H) => H.readback v) result
      check s!"{root} {b} {n}: the value {value}" (obs == .nat value)
      steps := steps ++ [c.steps]
    check s!"{root}: the untaken arm costs nothing (steps at n = 10 and 100000: {steps.take 2})"
      (steps[0]? == steps[1]?)
    check s!"{root}: the taken arm costs its work (steps at n = 10 and 1000: {steps.drop 2})"
      (steps[2]?.getD 0 < steps[3]?.getD 0)
    IO.println s!"PASS counters {root} sparse casesOn: steps {steps} at (b, n) = (1, 10), (1, 100000), (0, 10), (0, 1000)"

def run (logs : System.FilePath) : IO Unit := do
  IxCCTests.Recheck.Rc.Fixtures.verify
  controls
  sparseSteps
  let mut report := ["root\tn\tseed\tsteps\tcharges\talloc_attempts\talloc_calls\tallocated_cells\tinc_attempts\tinc_calls\tinc_units\tdynamic_inc_units\tdec_attempts\tdec_calls\tfreed_cells\tlive\tpeak_live"]
  let counterCases := cases ++ [(8, 2)]
  for name in IxCCTests.Recheck.Rc.Fixtures.roots do
    let compiled ← compile name
    save logs compiled
    let P := compiled.artifact.front.cfg
    let some root := P.base.exports.head? | throw (IO.userError "no counter root")
    for (n, seed) in counterCases do
      let args := [Own.RVal.lit (.nat n), .lit (.nat seed)]
      let (result, c) ← IO.ofExcept (← IO.lazyPure fun _ => runCounted P clock root args)
      let plain ← IO.lazyPure fun _ => Cfg.Rc.run P clock root args
      check (name ++ ": counted outcome/value/heap differs from production Rc.run") (result == plain)
      let value ← observation name (fun (v, H) => H.readback v) result
      check (name ++ ": counted complete value") (value == expected name n seed)
      let some H := (match result with | .ok (_, H) => some H | _ => none)
        | throw (IO.userError "counter result is not successful")
      let outputCells := if name == "sharedReverse" then 2 * n + 1 else n
      check (name ++ ": exact independently expected escaping cell count") (c.live == outputCells)
      check (name ++ ": successful operation attempts differ")
        (c.allocAttempts == c.allocCalls && c.incAttempts == c.incCalls &&
          c.decAttempts == c.decCalls && c.resetAttempts == c.resetCalls &&
          c.reuseAttempts == c.reuseCalls)
      check (name ++ ": dynamic event conservation")
        (c.allocations == c.frees + c.live && c.allocations == H.size && c.live == liveCells H)
      check (name ++ ": bounded actual allocation/RC/free work")
        (c.allocations - c.resetUnique - c.reuseInPlace ≤ 4 * n + 2 && c.peakLive ≤ 4 * n + 2 &&
          c.incUnits ≤ 128 * (n + 1) && c.decCalls ≤ 128 * (n + 1) &&
          c.frees - c.resetUnique - c.reuseInPlace ≤ 4 * n + 2)
      if n > 0 then
        check (name ++ ": RC/FBIP operations really executed")
          (c.allocations > 0 && (c.incCalls > 0 || c.reuseInPlace > 0) &&
            (c.decCalls > 0 || c.resetCalls > 0))
        if name != "sharedReverse" then
          check (name ++ ": intermediate list cells actually recycled or freed") (c.frees ≥ n)
        if name == "reverseList" then
          check (name ++ ": Track A4 FBIP reuses list cells in place") (c.reuseInPlace ≥ n)
      if n ≥ 2 then
        if name == "sharedReverse" then
          -- With Track A3 interprocedural `@[borrowed]` inference, `List.reverseAux` borrows the
          -- traversed list `xs`, so projected tails stay borrowed with zero dynamic cell incs and
          -- zero frees while `xs` and `ys` both escape (`allocations == outputCells == 2 * n + 1`).
          check (name ++ ": nonempty shared traversal either retains a dynamic cell or borrows with zero frees")
            (c.dynamicIncUnits > 0 || (c.frees == 0 && c.allocations == outputCells && c.incUnits ≥ n))
        else
          check (name ++ ": nonempty projected tail retains a dynamic cell or reuses in place")
            (c.dynamicIncUnits > 0 || c.reuseInPlace ≥ n)
      -- Clock refusals must agree exactly; no successful event is inferred
      -- from a step whose charge is refused at clock zero.
      for k in [0, 1, 2, 3] do
        let (short, _) ← IO.ofExcept (← IO.lazyPure fun _ => runCounted P k root args)
        let reference ← IO.lazyPure fun _ => Cfg.Rc.run P k root args
        check s!"{name}: exact bounded-clock differential {k}" (short == reference)
      report := report ++ [countsLine name n seed c]
      IO.println s!"PASS counters {name} {n} {seed}: alloc={c.allocations}, inc={c.incUnits}, dec={c.decCalls}, reset={c.resetCalls}, reuse={c.reuseInPlace}/{c.reuseCalls}, free={c.frees}, live={c.live}, peak={c.peakLive}"
  IO.FS.writeFile (logs / "counters.tsv") (String.intercalate "\n" report ++ "\n")

end IxCCTests.Pipeline.Rc.Counters
