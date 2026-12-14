import Ix.Cert.ProgramBridge.Tiling2Check.SemCheck
import Aiur.Tiling.Export
import Aiur.Tiling.PeriodicCompact
import CertiFriP3.WireZk

set_option autoImplicit false

/-! # `tilingCircuitSemB` on key bytes (`check-tiling2-sem`)

Decodes a `lean-tiling2-v1` outer verifying key, pairs each of its circuits with the tiling
circuit it should mean, and prints `tilingCircuitSemB` and the time it took. Soundness of the
check is `tilingCircuitSem_of_checkB`; this program shows that the check returns `true`, and at
what cost, which no theorem states.

## Where the tiling circuit comes from

* **`--layout <layout.json>`**: the circuits the exporter wrote (`TilingExport2`,
  `ix-tiling-v2-layout-1`), in the circuit order of `OuterTiling2MixedLink`: `narrow_circuits`,
  then the `circuit` of each of `wide_units`, then `compact_circuits`; for a key of one circuit
  and a layout with `single_circuit`, that circuit. Each is `Graph.circuit` of the exported
  graph, which is `Graph.ofCircuit` of the circuit the exporter built: the same expressions up to
  the exporter's own sharing, not the same Lean term.
* **without `--layout`**: only what the key's widths determine. A circuit with the widths of a
  narrow shard of width `W` is paired with `Periodic.narrowCircuit W (k * labelsPer) (k * idsPer)`
  for the `k`-th such circuit (`--labels-per-shard`, `--ids-per-shard`, both `0` by default, which
  is right for one shard); a circuit with no zeros, two lookups and the widths of a compact table
  is paired with `Compact.circuit` of that `nFixed`. Any other circuit (a wide unit) has no
  candidate and is reported as unchecked.
* **`--self`**: a circuit without a candidate is paired with the key graph read back as
  expressions. This says nothing about what the key means; it exercises the checker, and both of
  its methods, on the shapes of the real constraints.

`--paths` also runs the two methods of the check separately on every constraint and on the
lookups, and prints the sizes of the normal forms and the budget they used.

The normal-form method works within a budget (`Budget`, `PolyHom.lean`), by default
`Budget.standard`; `--node-budget` and `--budget` set its two bounds. When a check returns `false`
the program says whether the budget ran out, and on which side: the check fails closed, it does
not run on.

Exit code `0`: every circuit had a candidate other than itself and passed. `1`: some check
returned `false`. `2`: bad input, or some circuit was unchecked or only checked against itself.

```
check-tiling2-sem [--layout <layout.json>] [--width <W>] [--labels-per-shard <n>]
    [--ids-per-shard <n>] [--node-budget <n>] [--budget <n>] [--self] [--paths] <key.vk>…
```
-/

namespace Ix.Cert.ProgramBridge.Tiling2Check.Run

open CertiFri CertiFri.P3 CertiFri.P3.Wire CertiFri.Stark
open Ix.Cert.MultiStark (Fp)
open Aiur.Scalar.Circuit (ArithExpr)
open Lean (Json)

structure Options where
  layout : Option String := none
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

/-! ## Candidates -/

/-- One exported graph as a tiling circuit. -/
def circuitOfJson (j : Json) : Except String (Aiur.Tiling.Circuit Fp) := do
  let g ← Aiur.Tiling.Export.parseGraph (F := Fp) j
  let fw ← (← j.getObjVal? "fixed_width").getNat?
  return { g.circuit with fixedWidth := fw }

/-- The circuits of a layout for a key of `n` circuits, each with a description. -/
def layoutCircuits (j : Json) (n : ℕ) :
    Except String (List (String × Aiur.Tiling.Circuit Fp)) := do
  match n, j.getObjVal? "single_circuit" with
  | 1, .ok sc =>
    let c ← circuitOfJson (← sc.getObjVal? "circuit")
    return [("layout single_circuit.circuit", c)]
  | _, _ =>
    let narrow ← (← (← j.getObjVal? "narrow_circuits").getArr?).toList.mapM circuitOfJson
    let wide ← match j.getObjVal? "wide_units" with
      | .ok w => do
        (← w.getArr?).toList.mapM fun u => do circuitOfJson (← u.getObjVal? "circuit")
      | .error _ => pure []
    let compact ← (← (← j.getObjVal? "compact_circuits").getArr?).toList.mapM circuitOfJson
    return narrow.zipIdx.map (fun (c, k) => (s!"layout narrow_circuits[{k}]", c)) ++
      wide.zipIdx.map (fun (c, k) => (s!"layout wide_units[{k}].circuit", c)) ++
      compact.zipIdx.map (fun (c, k) => (s!"layout compact_circuits[{k}]", c))

/-- What the widths of the key's circuits determine: narrow shards and compact tables. -/
def shapeCircuits (o : Options) (cs : List (CertiFri.Stark.Circuit Goldilocks)) :
    List (Option (String × Aiur.Tiling.Circuit Fp)) :=
  let W := o.width.getD ((cs.head?.map (·.mainWidth)).getD 0)
  let rec go (k : ℕ) : List (CertiFri.Stark.Circuit Goldilocks) →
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
          some (s!"Compact.circuit (nFixed := {nFixed}) {W}",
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
def selfCircuit (kc : CertiFri.Stark.Circuit Goldilocks) : Option (Aiur.Tiling.Circuit Fp) := do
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
def runBudget (b : Budget) (kc : CertiFri.Stark.Circuit Goldilocks)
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
def runPaths (b : Budget) (kc : CertiFri.Stark.Circuit Goldilocks)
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

/-- The result on one key: circuits that failed, and circuits unchecked or self-checked. -/
def runKey (o : Options) (layout : Option Json) (path : String) : IO (ℕ × ℕ) := do
  let bytes ← IO.FS.readBinFile path
  let key? : Option (String × Key) :=
    match decodeKey bytes with
    | some k => some ("decodeKey", k)
    | none => (decodeZkKey bytes).map fun z => ("decodeZkKey", z.key)
  let some (how, k) := key?
    | IO.println s!"{path}: {bytes.size} bytes, neither decodeKey nor decodeZkKey accepts it"
      return (0, 1)
  let cs := (k.circuits.map KeyCircuit.toCircuit).toList
  IO.println s!"{path}: {bytes.size} bytes, {how}, {cs.length} circuits, \
    stage1Pinning={k.params.stage1Pinning}, logBlowup={k.params.logBlowup}"
  let cands : List (Option (String × Aiur.Tiling.Circuit Fp)) ←
    match layout with
    | some j =>
      match layoutCircuits j cs.length with
      | .ok l =>
        if l.length = cs.length then pure (l.map some)
        else
          IO.println s!"  the layout has {l.length} circuits, the key {cs.length}"
          pure (cs.map fun _ => none)
      | .error e =>
        IO.println s!"  layout: {e}"
        pure (cs.map fun _ => none)
    | none => pure (shapeCircuits o cs)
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
  return (failed, unchecked)

end Ix.Cert.ProgramBridge.Tiling2Check.Run

open Ix.Cert.ProgramBridge.Tiling2Check.Run in
def main (args : List String) : IO UInt32 := do
  match parseArgs {} args with
  | .error e =>
    IO.eprintln e
    return 2
  | .ok o =>
    if o.keys.isEmpty then
      IO.eprintln "usage: check-tiling2-sem [--layout <layout.json>] [--width <W>] \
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
    let mut failed := 0
    let mut unchecked := 0
    for path in o.keys do
      let (f, u) ← runKey o layout path
      failed := failed + f
      unchecked := unchecked + u
    IO.println s!"failed: {failed}, unchecked or self-checked: {unchecked}"
    return if failed > 0 then 1 else if unchecked > 0 then 2 else 0
