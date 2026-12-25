import Ix.Cert.ProgramBridge.Tiling2Check.Links
import Aiur.Tiling.Export
import Aiur.Tiling.PeriodicMixed
import MultiStark.StarkShrinkNarrow
import Cryptix.CertiFRI.P3.WireZk

set_option autoImplicit false

/-! # `tilingCircuitSemB` and `mixedSemClosedB` on key bytes (`check-tiling2-sem`)

Decodes a `lean-tiling2-v1` outer verifying key, pairs each of its circuits with the tiling
circuit it should mean, and prints `tilingCircuitSemB` per circuit, then the Boolean of the whole
Mixed link, `mixedSemClosedB` (`Links.lean`), and the time each took. Soundness is
`tilingCircuitSem_of_checkB`, `mixedSem_of_checkB` and `mixedSem_of_closedB`; this program shows
that the checks return `true`, and at what cost, which no theorem states.

## Where the tiling circuits come from

* **`--layout <layout.json>`** (the exporter's `ix-tiling-v2-layout-1`, as the bundle writes it
  for each hop): the Lean terms of `OuterTiling2MixedLink`, built from the layout's numbers and
  names, not from its graphs. With `W := width`, `n := shards`, `labelsPer := labels_per_shard`,
  `idsPer := ids_per_shard`, `buses :=` the layout's `buses` (the exporter's `S.buses`, every
  entry): circuit `k < n` against `Periodic.narrowCircuit W (k * labelsPer) (k * idsPer)`; then
  for each of `wide_units`, `WideUnit.circuit idOf buses W` of the chip of that name in the
  fixed-hop program (below); then for each of `compact`, `Compact.circuit W` with that `n_fixed`.
  For a key of one circuit and a layout with `single_circuit`, that circuit's exported graph
  instead (the Single link; no Lean term is built for it here).
* **`--fixed-hop-wide '["<chip>", …]'`** without `--layout`: the hop's wide list, as the bundle
  script passes it. Shards are the leading circuits with the widths of a shard of width `W`
  (`--width`, else circuit 0's), with offsets `k * --labels-per-shard`, `k * --ids-per-shard`
  (both `0` by default, right for one shard); then the named wide units; then a compact table for
  each remaining circuit, with `nFixed` read from the key's fixed width. The bus entries are only
  the ones the wide units read, with the code `tag + 4 * sub` and **the short flag read from the
  key** (a key lookup of 4 arguments is on a short bus); this is lane `keydiff`'s term
  (`t2-interface.md` section 15.2).
* **neither**: only what the key's widths determine (narrow shards, compact tables); a wide unit
  has no candidate and is reported as unchecked. **`--self`** then pairs a circuit without a
  candidate with the key graph read back as expressions: this says nothing about what the key
  means; it exercises the checker on the shapes of the real constraints.

**The fixed-hop program.** Hops 2 to 4 are `FixedHop(previous key)`. The program is compiled once
as the trace export compiles it (`fixedHopDepthSystem`), with a placeholder predecessor key: the
key enters only two map tables, so the chips and the callable numbers (`idOf := callables.idxOf`)
do not depend on it (`t2-interface.md` section 15.3). A wide unit is the last chip of its name,
as in the exporter's name table; the layout's `chip_index` is reported beside it.

**What a `true` transfers to.** `mixedSem_of_closedB` gives the three `TilingCircuitSem` fields at
every `S` with `S.shards.length = n`, `S.width = W`, `S.buses = buses` and
`S.circuit k = narrowCircuit W (k * labelsPer) (k * idsPer)` for `k < n`, at the `idOf`, wide
units and tables printed. With `--layout` these are the exporter's values; with
`--fixed-hop-wide` the bus list has only the entries the units read, so it transfers only to an
`S` whose `buses` is that list.

`--paths` also runs the two methods of the check separately on every constraint and on the
lookups, and prints the sizes of the normal forms and the budget they used. The normal-form
method works within a budget (`Budget`, `PolyHom.lean`), by default `Budget.standard`;
`--node-budget` and `--budget` set its two bounds. When a check returns `false` the program says
whether the budget ran out, and on which side: the check fails closed, it does not run on.

Exit code `0`: every circuit had a candidate other than itself and passed, and so did the link's
Boolean where one was evaluated. `1`: some check returned `false`. `2`: bad input, or some circuit
was unchecked or only checked against itself.

```
check-tiling2-sem [--layout <layout.json>] [--fixed-hop-wide <JSON list of chip names>]
    [--width <W>] [--labels-per-shard <n>] [--ids-per-shard <n>] [--node-budget <n>]
    [--budget <n>] [--self] [--paths] <key.vk>…
```
-/

namespace Ix.Cert.ProgramBridge.Tiling2Check.Run

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.Stark
open Ix.Cert.MultiStark (Fp)
open Aiur.Scalar.Circuit (ArithExpr)
open Aiur.Tiling.Periodic (WideUnit Buses Sharded Compact)
open Lean (Json)

structure Options where
  layout : Option String := none
  wide : Option (List String) := none
  width : Option ℕ := none
  labelsPer : ℕ := 0
  idsPer : ℕ := 0
  self : Bool := false
  paths : Bool := false
  budget : Budget := Budget.standard
  keys : List String := []

def parseArgs (o : Options) : List String → Except String Options
  | [] => .ok { o with keys := o.keys.reverse }
  | "--layout" :: p :: rest => parseArgs { o with layout := some p } rest
  | "--fixed-hop-wide" :: l :: rest =>
    match Json.parse l >>= (·.getArr?) >>= (·.toList.mapM (·.getStr?)) with
    | .ok names => parseArgs { o with wide := some names } rest
    | .error e => .error s!"--fixed-hop-wide: not a JSON list of names: {e}"
  | "--width" :: n :: rest =>
    match n.toNat? with
    | some n => parseArgs { o with width := some n } rest
    | none => .error s!"--width: not a number: {n}"
  | "--labels-per-shard" :: n :: rest =>
    match n.toNat? with
    | some n => parseArgs { o with labelsPer := n } rest
    | none => .error s!"--labels-per-shard: not a number: {n}"
  | "--ids-per-shard" :: n :: rest =>
    match n.toNat? with
    | some n => parseArgs { o with idsPer := n } rest
    | none => .error s!"--ids-per-shard: not a number: {n}"
  | "--node-budget" :: n :: rest =>
    match n.toNat? with
    | some n => parseArgs { o with budget := { o.budget with node := n } } rest
    | none => .error s!"--node-budget: not a number: {n}"
  | "--budget" :: n :: rest =>
    match n.toNat? with
    | some n => parseArgs { o with budget := { o.budget with total := n } } rest
    | none => .error s!"--budget: not a number: {n}"
  | "--self" :: rest => parseArgs { o with self := true } rest
  | "--paths" :: rest => parseArgs { o with paths := true } rest
  | a :: rest =>
    if a.startsWith "--" then .error s!"unknown option {a}"
    else parseArgs { o with keys := a :: o.keys } rest

/-! ## The layout's numbers and names -/

def natField (j : Json) (k : String) : Except String ℕ := do (← j.getObjVal? k).getNat?

/-- One entry `[tag, sub, code, short]` of the layout's `buses` (field elements as decimal
strings, below the modulus). -/
def parseBus (e : Json) : Except String ((Fp × Fp) × ℕ × Bool) := do
  let a ← e.getArr?
  let num (i : ℕ) : Except String ℕ := do
    let s ← (← e.getArrVal? i).getStr?
    match s.toNat? with
    | some v => pure v
    | none => .error s!"bus entry: not a number: {s}"
  unless a.size = 4 do .error s!"bus entry of {a.size} fields"
  let tag ← num 0
  let sub ← num 1
  let code ← num 2
  let short ← (← e.getArrVal? 3).getBool?
  return (((tag : Fp), (sub : Fp)), code, short)

/-- What `mixedSemClosedB` needs from a layout, with the wide units as `(chip, chip_index)`. -/
structure LayoutData where
  W : ℕ
  n : ℕ
  labelsPer : ℕ
  idsPer : ℕ
  buses : Buses Fp
  wide : List (String × ℕ)
  nFixed : List ℕ

def layoutData (j : Json) : Except String LayoutData := do
  let W ← natField j "width"
  let n ← natField j "shards"
  let labelsPer ← natField j "labels_per_shard"
  let idsPer ← natField j "ids_per_shard"
  let buses ← (← (← j.getObjVal? "buses").getArr?).toList.mapM parseBus
  let wide ← match j.getObjVal? "wide_units" with
    | .ok w => (← w.getArr?).toList.mapM fun u => do
        return (← (← u.getObjVal? "chip").getStr?, ← natField u "chip_index")
    | .error _ => pure []
  let nFixed ← (← (← j.getObjVal? "compact").getArr?).toList.mapM fun c => natField c "n_fixed"
  return { W, n, labelsPer, idsPer, buses, wide, nFixed }

/-- One exported graph as a tiling circuit. -/
def circuitOfJson (j : Json) : Except String (Aiur.Tiling.Circuit Fp) := do
  let g ← Aiur.Tiling.Export.parseGraph (F := Fp) j
  let fw ← (← j.getObjVal? "fixed_width").getNat?
  return { g.circuit with fixedWidth := fw }

/-- The packed circuit of a layout with `single_circuit`, for a key of one circuit. -/
def singleCircuit? (j : Json) : Option (Aiur.Tiling.Circuit Fp) :=
  match j.getObjVal? "single_circuit" >>= (·.getObjVal? "circuit") >>= circuitOfJson with
  | .ok c => some c
  | .error _ => none

/-! ## Wide units of the fixed-hop program -/

/-- The chips of the depth system of `FixedHop::verify_root` and the names of its callables
(the functions, then the maps, of the depth bytecode), as the trace export writes them
(`Aiur/Aiur/Trace/Export.lean`, `exportBytecode` and `exportTraceSection`). Lane `keydiff`,
`t2-interface.md` section 15.2, as it is. -/
def fixedHopDepthSystem (pred : ByteArray) :
    Except String (List (Aiur.Circuit.Chip Fp) × List String) := do
  let program := MultiStark.StarkShrinkNarrow.FixedHopKey.program pred
  let entry := MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry
  let prepared ← Aiur.Modules.prepare program [entry]
  let exported ← prepared.exportExecution
  let compiled ← prepared.compileOptimized {}
  let physical ← Aiur.Optimized.Physical.prepare compiled.circuit.artifact
  let (cfg, _, bytecode) ← Aiur.Trace.exportBytecode MultiStark.modulus
    compiled.circuit.inlined.program compiled.circuit.artifact physical exported
  pure ((Aiur.Optimized.Depth.system cfg physical.system).chips,
    bytecode.functions.map (·.name) ++ bytecode.maps.map (·.name))

/-- The compiled fixed-hop program: its chips and the callable numbering. -/
structure FixedHop where
  chips : List (Aiur.Circuit.Chip Fp)
  callables : List String

def FixedHop.idOf (fh : FixedHop) (n : String) : ℕ := fh.callables.idxOf n

/-- The wide unit of the last chip of that name (the exporter's name table keeps the last). -/
def FixedHop.unit? (fh : FixedHop) (name : String) : Option (WideUnit Fp) :=
  (fh.chips.filter (·.name == name)).getLast?.map fun c => (⟨c, 0, 0⟩ : WideUnit Fp)

/-- `acc` with the bus entries the unit `u` reads and `acc` does not have: the code of a key is
`tag + 4 * sub`; `short` says, per narrow lookup of the unit, whether the bus is a short one.
Lane `keydiff`'s `wideBuses`, starting from `acc`. -/
def addWideBuses (idOf : String → ℕ) (W : ℕ) (acc : Buses Fp) (u : WideUnit Fp)
    (short : List Bool) : Buses Fp :=
  let keys := (u.looks idOf).flatMap fun l => (l.rowKeysS W).map (·.1)
  (keys.zip short).foldl (init := acc) fun acc (k, lane) =>
    if (acc.lookup k).isSome then acc else acc ++ [(k, ZMod.val k.1 + 4 * ZMod.val k.2, lane)]

/-- The bus entries the units read, the short flag of each from the first key lookup on that
bus: the `t`-th unit is read against circuit `nShards + t` of the key. -/
def keyBuses (idOf : String → ℕ) (units : List (WideUnit Fp)) (W nShards : ℕ)
    (cs : List (Cryptix.CertiFRI.Stark.Circuit Goldilocks)) : Buses Fp :=
  units.zipIdx.foldl (init := []) fun acc (u, t) =>
    addWideBuses idOf W acc u
      ((cs[nShards + t]?.map fun kc =>
        kc.graph.lookups.toList.map fun lk => lk.args.size == 4).getD [])

/-- The bus keys the units read, in order, without repeats. -/
def unitBusKeys (idOf : String → ℕ) (W : ℕ) (units : List (WideUnit Fp)) : List (Fp × Fp) :=
  (units.flatMap fun u => (u.looks idOf).flatMap fun l => (l.rowKeysS W).map (·.1)).foldl
    (init := []) fun acc k => if acc.contains k then acc else acc ++ [k]

/-! ## The plan: the arguments of `mixedSemClosedB` -/

structure Plan where
  W : ℕ
  n : ℕ
  labelsPer : ℕ
  idsPer : ℕ
  buses : Buses Fp
  idOf : String → ℕ
  units : List (WideUnit Fp)
  tables : List (Compact Fp)
  /-- Where the bus entries came from. -/
  busesFrom : String

/-- The circuit of each position, as `mixedSemClosedB` pairs them. -/
def Plan.circuits (P : Plan) : List (String × Aiur.Tiling.Circuit Fp) :=
  (List.range P.n).map (fun k =>
      (s!"Periodic.narrowCircuit {P.W} {k * P.labelsPer} {k * P.idsPer}",
        Aiur.Tiling.Periodic.narrowCircuit (F := Fp) P.W (k * P.labelsPer) (k * P.idsPer))) ++
    P.units.map (fun u =>
      (s!"WideUnit.circuit idOf buses {P.W} of {u.chip.name} (callable {P.idOf u.chip.name})",
        u.circuit P.idOf P.buses P.W)) ++
    P.tables.map fun T => (s!"Compact.circuit {P.W} (nFixed := {T.nFixed})", T.circuit P.W)

/-- The plan a layout gives. -/
def layoutPlan (L : LayoutData) (fh : Option FixedHop) : Except String Plan := do
  let r : (String → ℕ) × List (WideUnit Fp) ← match fh, L.wide with
    | _, [] => pure (fun _ => 0, [])
    | none, _ => .error "the layout has wide units and the fixed-hop program is not compiled"
    | some fh, wide => do
      let units ← wide.mapM fun (name, _) =>
        match fh.unit? name with
        | some u => .ok u
        | none => .error s!"no chip named {name} in the fixed-hop program"
      pure (fh.idOf, units)
  let (idOf, units) := r
  return { W := L.W, n := L.n, labelsPer := L.labelsPer, idsPer := L.idsPer, buses := L.buses,
           idOf, units, tables := L.nFixed.map fun k => ⟨k, []⟩,
           busesFrom := s!"the layout's buses ({L.buses.length} entries)" }

/-- The plan `--fixed-hop-wide` gives on a key. -/
def keyPlan (o : Options) (fh : FixedHop) (names : List String)
    (cs : List (Cryptix.CertiFRI.Stark.Circuit Goldilocks)) : Except String Plan := do
  let W := o.width.getD ((cs.head?.map (·.mainWidth)).getD 0)
  let n := (cs.takeWhile fun kc =>
    kc.mainWidth == W && kc.preprocessedWidth == Aiur.Tiling.Periodic.fixedWidth W).length
  let units ← names.mapM fun name =>
    match fh.unit? name with
    | some u => .ok u
    | none => .error s!"no chip named {name} in the fixed-hop program"
  let buses := keyBuses fh.idOf units W n cs
  let tables : List (Compact Fp) :=
    (cs.drop (n + units.length)).map fun kc => ⟨kc.preprocessedWidth - 3, []⟩
  return { W, n, labelsPer := o.labelsPer, idsPer := o.idsPer, buses, idOf := fh.idOf, units,
           tables,
           busesFrom := s!"the entries the wide units read, short flags from the key \
             ({buses.length} entries)" }

/-! ## Candidates without a plan -/

/-- What the widths of the key's circuits determine: narrow shards and compact tables. -/
def shapeCircuits (o : Options) (cs : List (Cryptix.CertiFRI.Stark.Circuit Goldilocks)) :
    List (Option (String × Aiur.Tiling.Circuit Fp)) :=
  let W := o.width.getD ((cs.head?.map (·.mainWidth)).getD 0)
  let rec go (k : ℕ) : List (Cryptix.CertiFRI.Stark.Circuit Goldilocks) →
      List (Option (String × Aiur.Tiling.Circuit Fp))
    | [] => []
    | kc :: rest =>
      if kc.mainWidth = W ∧ kc.preprocessedWidth = Aiur.Tiling.Periodic.fixedWidth W then
        some (s!"Periodic.narrowCircuit {W} {k * o.labelsPer} {k * o.idsPer}",
          Aiur.Tiling.Periodic.narrowCircuit (F := Fp) W (k * o.labelsPer) (k * o.idsPer)) ::
          go (k + 1) rest
      else
        let nFixed := kc.preprocessedWidth - 3
        if kc.graph.zeros.size = 0 ∧ kc.graph.lookups.size = 2 ∧ 3 ≤ kc.preprocessedWidth ∧
            nFixed ≤ W - 1 ∧ kc.mainWidth = 1 + (W - 1 - nFixed) then
          some (s!"Compact.circuit {W} (nFixed := {nFixed})",
            Aiur.Tiling.Periodic.Compact.circuit (F := Fp) ⟨nFixed, []⟩ W) :: go k rest
        else none :: go k rest
  go 0 cs

/-- One key node as an expression, from the expressions of the nodes before it. -/
def nodeExpr (W : ℕ) (buf : Array (Option (ArithExpr Fp))) :
    Node Goldilocks → Option (ArithExpr Fp)
  | .const c => some (.const (Ix.Cert.MultiStark.baseToFp c))
  | .var col => (colVar W col).map fun j => .var j
  | .add x y =>
    match buf.getD x none, buf.getD y none with
    | some a, some b => some (.add a b)
    | _, _ => none
  | .sub x y =>
    match buf.getD x none, buf.getD y none with
    | some a, some b => some (.sub a b)
    | _, _ => none
  | .mul x y =>
    match buf.getD x none, buf.getD y none with
    | some a, some b => some (.mul a b)
    | _, _ => none
  | .neg x => (buf.getD x none).map fun a => .sub (.const 0) a
  | _ => none

/-- The key graph read back as a tiling circuit (`--self`). -/
def selfCircuit (kc : Cryptix.CertiFRI.Stark.Circuit Goldilocks) : Option (Aiur.Tiling.Circuit Fp) := do
  let es := kc.graph.nodes.foldl (fun buf n => buf.push (nodeExpr kc.mainWidth buf n)) #[]
  let constraints ← kc.graph.zeros.toList.mapM fun z => es.getD z none
  let lookups ← kc.graph.lookups.toList.mapM fun lk => do
    let m ← es.getD lk.multiplicity none
    let as ← lk.args.toList.mapM fun a => es.getD a none
    pure (⟨m, as⟩ : Aiur.Tiling.Lookup Fp)
  pure { width := kc.mainWidth, fixedWidth := kc.preprocessedWidth, constraints, lookups }

/-! ## Running the check -/

/-- Evaluate `f ()`, print it after `label`, and print the time the evaluation took. -/
def timed (label : String) (f : Unit → Bool) : IO Bool := do
  let t0 ← IO.monoNanosNow
  let b := f ()
  IO.print s!"{label}: {b}"
  let t1 ← IO.monoNanosNow
  IO.println s!"  ({(t1 - t0) / 1000} us)"
  (← IO.getStdout).flush
  return b

/-- The number of nodes of an expression, as a tree. -/
def exprSize : ArithExpr Fp → ℕ
  | .const _ => 1
  | .var _ => 1
  | .add a b => exprSize a + exprSize b + 1
  | .sub a b => exprSize a + exprSize b + 1
  | .mul a b => exprSize a + exprSize b + 1

def circuitSize (C : Aiur.Tiling.Circuit Fp) : ℕ :=
  (C.constraints.map exprSize).sum +
    (C.lookups.map fun l => exprSize l.multiplicity + (l.args.map exprSize).sum).sum

/-- Where the normal-form method stands with the budget `b` on this pair: what each of its three
passes used, or that it ran out. -/
def runBudget (b : Budget) (kc : Cryptix.CertiFRI.Stark.Circuit Goldilocks)
    (C : Aiur.Tiling.Circuit Fp) : IO Unit := do
  let t0 ← IO.monoNanosNow
  let (polys, left) := keyPolysRun b.node b.total C.width kc.graph.nodes
  let sizes := polys.toList.map fun p => (p.map (·.length)).getD 0
  let noPoly := (polys.toList.filter (·.isNone)).length
  let used := match left with
    | some f => s!"used {b.total - f} of {b.total} units"
    | none => s!"RAN OUT OF BUDGET (one operation over {b.node} units, or {b.total} in all)"
  IO.print s!"    normal forms of {polys.size} key nodes: none for {noPoly}, largest \
    {sizes.foldl max 0} terms, {sizes.sum} terms in all; {used}"
  let t1 ← IO.monoNanosNow
  IO.println s!"  ({(t1 - t0) / 1000} us)"
  let side (what : String) (left : Option ℕ) : IO Unit :=
    match left with
    | some f => IO.println s!"    normal forms of the circuit's {what}: used {b.total - f} units"
    | none => IO.println s!"    normal forms of the circuit's {what}: RAN OUT OF BUDGET"
  side "constraints" ((exprPolysF b.node C.constraints b.total).map (·.2))
  side "lookups" ((lookupsPolyF b.node C.lookups b.total).map (·.2))

/-- The two methods of the check, each on its own. -/
def runPaths (b : Budget) (kc : Cryptix.CertiFRI.Stark.Circuit Goldilocks)
    (C : Aiur.Tiling.Circuit Fp) : IO Unit := do
  let nodes := keyNodesFp kc
  let _ ← timed "    topoB" fun _ => topoB nodes
  let s := seed nodes
  let zidx := zeroIndex kc.graph.zeros
  let byReplay := C.constraints.filter fun e =>
    replayConstraintB s kc.graph.zeros zidx C.width C.fixedWidth e
  let _ ← timed s!"    replay: constraints {byReplay.length}/{C.constraints.length}, lookups"
    fun _ => replayLookupsB kc C s
  let _ ← timed "    normal form: all constraints" fun _ =>
    polyConstraintsB b kc C.width C.constraints
  let _ ← timed "    normal form: lookups" fun _ => polyLookupsB b kc C
  runBudget b kc C

/-- The bus entries the wide units read, as `(tag, sub) ↦ (code, short)` in `P.buses`. -/
def showUnitBuses (P : Plan) : String :=
  toString <| (unitBusKeys P.idOf P.W P.units).map fun k =>
    (ZMod.val k.1, ZMod.val k.2, (P.buses.lookup k).map fun e => (e.1, e.2))

/-- The link's Boolean for a plan, with what a `true` transfers to. -/
def runPlan (P : Plan) (sys? : Option (String × System Goldilocks Digest)) : IO (ℕ × ℕ) := do
  IO.println s!"  plan: W = {P.W}, {P.n} shards (labels per shard {P.labelsPer}, ids per shard \
    {P.idsPer}), {P.units.length} wide units, tables with nFixed {P.tables.map (·.nFixed)}; \
    buses: {P.busesFrom}"
  unless P.units.isEmpty do
    IO.println s!"  wide units: {P.units.map fun u => (u.chip.name, P.idOf u.chip.name)}"
    IO.println s!"  bus entries the wide units read ((tag, sub, (code, short))): {showUnitBuses P}"
  match sys? with
  | none =>
    IO.println "  mixedSemClosedB: not evaluated (the key gives no system)"
    return (0, 1)
  | some (how, sys) =>
    let b ← timed s!"  mixedSemClosedB sys W n labelsPer idsPer buses idOf wideUnits tables \
      (sys := {how})" fun _ =>
        mixedSemClosedB sys P.W P.n P.labelsPer P.idsPer P.buses P.idOf P.units P.tables
    let mut failed := if b then 0 else 1
    if P.n = 1 then
      let b1 ← timed s!"  mixedSemB sys (tilingStandIn W 1 buses) idOf wideUnits tables" fun _ =>
        mixedSemB sys (tilingStandIn P.W 1 P.buses) P.idOf P.units P.tables
      unless b1 do failed := failed + 1
    return (failed, 0)

/-- The result on one key: checks that failed, and circuits unchecked or self-checked. -/
def runKey (o : Options) (layout : Option Json) (fh : Option FixedHop) (path : String) :
    IO (ℕ × ℕ) := do
  let bytes ← IO.FS.readBinFile path
  let key? : Option (String × Key) :=
    match decodeKey bytes with
    | some k => some ("decodeKey", k)
    | none => (decodeZkKey bytes).map fun z => ("decodeZkKey", z.key)
  let some (how, k) := key?
    | IO.println s!"{path}: {bytes.size} bytes, neither decodeKey nor decodeZkKey accepts it"
      return (0, 1)
  -- `mixedSemB` reads only `sys.circuits`, which is `k.circuits.map KeyCircuit.toCircuit` in
  -- every one of these systems; the one named is the one the hop's link is about.
  let sys? : Option (String × System Goldilocks Digest) :=
    match decodeKey bytes with
    | some k =>
      match k.toSystem, k.toPinnedSystem with
      | some s, _ => some ("Key.toSystem", s)
      | none, some s => some ("Key.toPinnedSystem", s)
      | none, none => none
    | none => (decodeZkKey bytes).bind fun z => z.toSystem.map fun s => ("ZkKey.toSystem", s)
  let cs := (k.circuits.map KeyCircuit.toCircuit).toList
  IO.println s!"{path}: {bytes.size} bytes, {how}, {cs.length} circuits, \
    stage1Pinning={k.params.stage1Pinning}, logBlowup={k.params.logBlowup}"
  let plan? : Except String (Option Plan) :=
    match layout, o.wide, fh with
    | some j, _, _ =>
      if cs.length = 1 ∧ (singleCircuit? j).isSome then .ok none
      else (layoutData j >>= fun L => layoutPlan L fh).map some
    | none, some names, some fh => (keyPlan o fh names cs).map some
    | _, _, _ => .ok none
  let plan ← match plan? with
    | .ok p => pure p
    | .error e =>
      IO.println s!"  plan: {e}"
      return (0, 1)
  let cands : List (Option (String × Aiur.Tiling.Circuit Fp)) ←
    match plan, layout with
    | some P, _ =>
      let l := P.circuits
      if l.length = cs.length then pure (l.map some)
      else
        IO.println s!"  the plan has {l.length} circuits, the key {cs.length}"
        return (0, 1)
    | none, some j =>
      match singleCircuit? j with
      | some C => pure [some ("layout single_circuit.circuit (exported graph)", C)]
      | none => pure (cs.map fun _ => none)
    | none, none => pure (shapeCircuits o cs)
  let mut failed := 0
  let mut unchecked := 0
  let mut i := 0
  for (kc, cand) in cs.zip cands do
    IO.println s!"  circuit {i}: main={kc.mainWidth} fixed={kc.preprocessedWidth} \
      nodes={kc.graph.nodes.size} zeros={kc.graph.zeros.size} lookups={kc.graph.lookups.size} \
      maxDeg={kc.maxConstraintDegree}"
    let cand' : Option (String × Aiur.Tiling.Circuit Fp × Bool) :=
      match cand with
      | some (d, C) => some (d, C, true)
      | none =>
        if o.self then (selfCircuit kc).map fun C => ("the key graph itself (--self)", C, false)
        else none
    match cand' with
    | none =>
      IO.println "    no candidate circuit: unchecked"
      unchecked := unchecked + 1
    | some (d, C, real) =>
      IO.println s!"    against {d}: {C.constraints.length} constraints, {C.lookups.length} \
        lookups, {circuitSize C} expression nodes"
      let b ← timed "    tilingCircuitSemB" fun _ => tilingCircuitSemWithB o.budget kc C
      unless b do failed := failed + 1
      unless real do unchecked := unchecked + 1
      unless b do
        IO.println s!"    widths: main {decide (kc.mainWidth = C.width)}, fixed \
          {decide (kc.preprocessedWidth = C.fixedWidth)}; in bounds: \
          {Aiur.Tiling.SingleCircuit.Circuit.inBounds C}"
      if o.paths || !b then runPaths o.budget kc C
    i := i + 1
  match plan with
  | some P =>
    let (f, u) ← runPlan P sys?
    failed := failed + f
    unchecked := unchecked + u
  | none => pure ()
  return (failed, unchecked)

/-- Compile the fixed-hop program if the options or the layout name wide units. -/
def fixedHopFor (o : Options) (layout : Option Json) : IO (Except String (Option FixedHop)) := do
  let fromLayout : Bool :=
    match layout with
    | some j =>
      match layoutData j with
      | .ok L => !L.wide.isEmpty
      | .error _ => false
    | none => false
  let needed := o.wide.isSome || fromLayout
  if !needed then return .ok none
  let t0 ← IO.monoMsNow
  match fixedHopDepthSystem (ByteArray.mk (Array.replicate 64 7)) with
  | .error e => return .error s!"the fixed-hop program does not compile: {e}"
  | .ok (chips, callables) =>
    let t1 ← IO.monoMsNow
    IO.println s!"fixed-hop program (placeholder predecessor key): {chips.length} chips, \
      {callables.length} callables ({t1 - t0} ms)"
    if let some j := layout then
      if let .ok L := layoutData j then
        for (name, idx) in L.wide do
          let byIndex := (chips[idx]?.map (·.name)).getD "(none)"
          unless byIndex == name do
            IO.println s!"  note: the layout's chip_index {idx} of {name} names {byIndex} here"
    return .ok (some ⟨chips, callables⟩)

end Ix.Cert.ProgramBridge.Tiling2Check.Run

open Ix.Cert.ProgramBridge.Tiling2Check.Run in
def main (args : List String) : IO UInt32 := do
  match parseArgs {} args with
  | .error e =>
    IO.eprintln e
    return 2
  | .ok o =>
    if o.keys.isEmpty then
      IO.eprintln "usage: check-tiling2-sem [--layout <layout.json>] \
        [--fixed-hop-wide <JSON list of chip names>] [--width <W>] \
        [--labels-per-shard <n>] [--ids-per-shard <n>] [--node-budget <n>] [--budget <n>] \
        [--self] [--paths] <key.vk>…"
      return 2
    let layout ← match o.layout with
      | none => pure none
      | some p => do
        match Lean.Json.parse (← IO.FS.readFile p) with
        | .ok j => pure (some j)
        | .error e =>
          IO.eprintln s!"{p}: {e}"
          return 2
    let fh ← match ← fixedHopFor o layout with
      | .ok fh => pure fh
      | .error e =>
        IO.eprintln e
        return 2
    let mut failed := 0
    let mut unchecked := 0
    for path in o.keys do
      let (f, u) ← runKey o layout fh path
      failed := failed + f
      unchecked := unchecked + u
    IO.println s!"failed: {failed}, unchecked or self-checked: {unchecked}"
    return if failed > 0 then 1 else if unchecked > 0 then 2 else 0
