import IxCC.Recheck.Rc.Produce
import IxCC.Fir.ShapeInfer
import IxCC.Fir.PolyShape
import IxCC.Fir.ShapeRoute
import IxCC.Fir.Print
import IxCC.Src.AutoHints

/-! # `fir-poly-probe`: shape certificates of a closure's `Fir`, monovariant and polyvariant

Runs a closure through the certified route's front half exactly as `ixcc compile --rc on` runs it
(`Src.AutoHints.normalizeEquationsJson`, `Recheck.ingress`, `Recheck.Config.forInput`,
`Recheck.RcReplay.produceFir`, with the middle end's inline retry and then without it, as
`Cli.withRetry`), then proposes and checks shape certificates for its `Fir` in six ways:

* `route-today`: `Fir.ShapeInfer.run F` with the default configuration, which is what the RC route's
  raw-word layout (`Cfg.Rc.Raw.withLayout`) read at `fbecd6b15`: no `indOf`, so no data entry;
* `route-new`: `Fir.ShapeRoute.cert F`, what it reads now (constructors typed by `indOf` from `Fir`);
* `mono-src`: `indOf` from the source program (as `tests-fir-shape`), one entry per inductive;
* `mono-fir`: `indOf` inferred from `Fir` alone (`Fir.PolyShape.inferIndOf`);
* `poly-src`, `poly-fir`: the checked polyvariant specialization (`Fir.PolyShape.specializeWithInfer`
  over that `indOf`, plan validated by `checkPolyPlan`), then the producer on the specialized
  program with the clones' inductive groups, checked on the specialized program.

For each: functions, data entries, `any` fields of data entries, variables whose native slot is a
64-bit word (`Cfg.Rc.Raw.raw64`), the checker's verdict and the time. With `--dump`, every data
entry of every mode, constructor names from the closure's metadata (a named closure). Exits 1 when
the closure does not reach `Fir` or when a checked mode's certificate is refused.

    fir-poly-probe CLOSURE.ixe EQUATIONS.json [--root NAME]... [--dump] -/

namespace IxCCTests.Fir.PolyProbe

open IxCC IxCC.Shape IxCC.Fir.ShapeInfer System Lean
open IxCC.Fir (FunId)

/-! ## Names (diagnostics only, from the closure's metadata) -/

structure Names where
  ofCId : Std.HashMap Nat String := {}

def Names.build (env : Ixon.V3.Env) (src : Src.Program) : Names := Id.run do
  let named := (Src.AutoHints.extractNamedMap env).toOption.getD {}
  let mut byAddr : Std.HashMap Ixon.Address Nat := {}
  for c in List.range src.size do
    if let some e := src.entry? c then byAddr := byAddr.insert e.addr c
  let mut ofCId : Std.HashMap Nat String := {}
  for (nm, a) in named.toList do
    if let some c := byAddr[a]? then
      ofCId := match ofCId[c]? with
        | some prev => if nm.length < prev.length then ofCId.insert c nm else ofCId
        | none => ofCId.insert c nm
  return { ofCId }

def Names.cid (n : Names) (c : Nat) : String := (n.ofCId[c]?).getD s!"#{c}"

/-- A constructor key: its source name, or the original's name with the clone's key for a
specialized clone (`plan`'s map). -/
def Names.key (n : Names) (m : Fir.PolyShape.PolyInstMap) : Key.CtorKey → String
  | k@(.src c) =>
    match m.clones.find? (·.specKey == k) with
    | some cl =>
      match cl.poly.orig with
      | .src o => s!"{n.cid o}@{cl.poly.instId}"
      | o => s!"{Fir.renderKey o}@{cl.poly.instId}"
    | none => n.cid c
  | k => Fir.renderKey k

/-! ## The front half -/

def front (bytes : ByteArray) (eqs : Json) (roots : List String) :
    IO (Except String (Ixon.V3.Env × Recheck.RcReplay.ProducedFir)) := do
  let env ← match Ixon.V3.decodeAnonymousEnv bytes with
    | .ok e => pure e
    | .error m => return .error s!"ingress: decode: {m}"
  let k1 ← match Src.AutoHints.normalizeEquationsJson env eqs roots with
    | .ok (k1, _) => pure k1
    | .error m => return .error s!"ingress: hints: {m}"
  let inp ← match Recheck.ingress bytes k1 [] with
    | .ok i => pure i
    | .error e => return .error e.render
  let cfg := Recheck.Config.forInput {} inp
  match Recheck.RcReplay.produceFir cfg inp with
  | .ok p => return .ok (env, p)
  | .error e1 =>
    match Recheck.RcReplay.produceFir cfg.noRetry inp with
    | .ok p => return .ok (env, p)
    | .error e2 => return .error s!"with the inline retry: {e1.render}; without it: {e2.render}"

/-! ## Shapes -/

/-- The inductive of a source constructor (as `tests-fir-shape` gives `Config.indOf`). -/
def indOfSrc (src : Src.Program) (c : Src.CId) : Option Src.CId :=
  match src.decl? c with
  | some (.ctor _ _ ind _ _ _ _) => some ind
  | _ => none

/-- Variables (parameters, bound variables, join parameters) whose native slot is a 64-bit word. -/
def wordSlots (P : Fir.Program) (cert : Fir.Shape.ShapeCert) : Nat :=
  ((Cfg.Rc.Raw.seed P cert).vars.toList.map (·.2.length)).foldl (· + ·) 0

/-- Data-entry fields whose shape's native slot is a 64-bit word. -/
def wordFields (cert : Fir.Shape.ShapeCert) : Nat :=
  cert.datas.foldl (init := 0) fun acc D =>
    D.ctors.foldl (init := acc) fun a (_, fl) => a + (fl.filter Cfg.Rc.Raw.raw64).length

structure Mode where
  name : String
  program : Fir.Program
  cert : Fir.Shape.ShapeCert
  instMap : Fir.PolyShape.PolyInstMap := {}
  note : String := ""
  produceMs : Nat
  checked : Bool
  checkMs : Nat

def Mode.line (m : Mode) : String :=
  s!"{m.name}: {m.program.funList.length} functions, {m.cert.datas.length} data entries \
    ({wordFields m.cert} word fields, {Fir.PolyShape.countAnyDataFields m.cert} any fields), \
    {wordSlots m.program m.cert} word slots; produced in {m.produceMs} ms, checked in \
    {m.checkMs} ms: {if m.checked then "ACCEPT" else "REFUSE"}{m.note}"

def timedPure {α : Type} (x : Unit → α) (probe : α → Bool) : IO (α × Nat) := do
  let t0 ← IO.monoMsNow
  let a := x ()
  -- an effect that depends on the value, so the timing brackets its computation
  if probe a then IO.print ""
  return (a, (← IO.monoMsNow) - t0)

def mono (name : String) (P : Fir.Program) (indOf : Src.CId → Option Src.CId) : IO Mode := do
  let (cert, ms) ← timedPure (fun _ => infer P { indOf }) (·.datas.length == 1000000007)
  let (ok, cms) ← timedPure (fun _ => Fir.Shape.check P cert) (· && false)
  return { name, program := P, cert, produceMs := ms, checked := ok, checkMs := cms }

def poly (name : String) (P : Fir.Program) (base : Src.CId → Option Src.CId) : IO Mode := do
  let (r, ms) ← timedPure (fun _ => Fir.PolyShape.specializeWithInfer P base)
    (fun r => match r with | .ok (P', _, _) => P'.funList.length == 1000000007 | .error _ => false)
  match r with
  | .error e =>
    return { name, program := P, cert := Fir.ShapeInfer.trivial P, produceMs := ms, checked := false, checkMs := 0
             note := s!" (specialization refused: {repr e})" }
  | .ok (P', plan, indOf') =>
    let (cert, ims) ← timedPure (fun _ => infer P' { indOf := indOf' }) (·.datas.length == 1000000007)
    let (ok, cms) ← timedPure (fun _ => Fir.Shape.check P' cert) (· && false)
    return { name, program := P', cert, instMap := plan.instMap, produceMs := ms + ims, checked := ok
             checkMs := cms
             note := s!"; {plan.instMap.clones.length} constructor clones, {plan.funs.length} \
               function entries for {P.funList.length} functions" }

def dumpData (n : Names) (m : Mode) : Array String := Id.run do
  let mut out := #[]
  for D in m.cert.datas do
    -- a clone group's inductive is a fresh number, not a constant of the closure
    let clone := D.ctors.any fun (k, _) => m.instMap.clones.any (·.specKey == k)
    let ind := if clone then "(specialized)" else n.cid D.ind
    out := out.push s!"  data {ind}: {D.ctors.map fun (k, fl) =>
      s!"{n.key m.instMap k} {fl.map render}"}"
  return out

def usage : String :=
  "usage: fir-poly-probe CLOSURE.ixe EQUATIONS.json [--root NAME]... [--dump]"

def parse : List String → List String → Bool → Option (List String × Bool)
  | [], roots, d => some (roots, d)
  | "--root" :: r :: rest, roots, d => parse rest (roots ++ [r]) d
  | "--dump" :: rest, roots, _ => parse rest roots true
  | _, _, _ => none

def main (args : List String) : IO UInt32 := do
  let closure :: eqFile :: rest := args | IO.eprintln usage; return 2
  let some (roots, dump) := parse rest [] false | IO.eprintln usage; return 2
  let bytes ← IO.FS.readBinFile closure
  let eqs ← match Json.parse (← IO.FS.readFile eqFile) with
    | .ok j => pure j
    | .error e => IO.eprintln s!"equations: {e}"; return 2
  let t0 ← IO.monoMsNow
  let (env, produced) ← match ← front bytes eqs roots with
    | .ok r => pure r
    | .error e => IO.eprintln s!"front half: {e}"; return 1
  let t1 ← IO.monoMsNow
  let P := produced.fir
  let names := Names.build env produced.src
  IO.println s!"front half: {P.funList.length} functions, {P.ctors.length} constructors, \
    {P.exports.length} exports in {t1 - t0} ms"
  let (today, tms) ← timedPure (fun _ => Fir.ShapeInfer.run P) (·.2 && false)
  let todayMode : Mode := { name := "route-today", program := P, cert := today.1, produceMs := tms
                            checked := today.2, checkMs := 0
                            note := if today.2 then "" else " (the route falls back to the trivial certificate)" }
  let (newCert, nms) ← timedPure (fun _ => Fir.ShapeRoute.cert P) (·.datas.length == 1000000007)
  let (newOk, ncms) ← timedPure (fun _ => Fir.Shape.check P newCert) (· && false)
  let newMode : Mode := { name := "route-new", program := P, cert := newCert, produceMs := nms
                          checked := newOk, checkMs := ncms
                          note := " (Fir.ShapeRoute.cert, what Cfg.Rc.Raw.withLayout now reads)" }
  let modes := [todayMode, newMode,
    ← mono "mono-src" P (indOfSrc produced.src),
    ← mono "mono-fir" P (Fir.PolyShape.inferIndOf P),
    ← poly "poly-src" P (indOfSrc produced.src),
    ← poly "poly-fir" P (Fir.PolyShape.inferIndOf P)]
  let mut failed := false
  for m in modes do
    IO.println m.line
    if dump then
      for l in dumpData names m do IO.println l
    if m.name != "route-today" && !m.checked then failed := true
  return if failed then 1 else 0

end IxCCTests.Fir.PolyProbe

def main (args : List String) : IO UInt32 := IxCCTests.Fir.PolyProbe.main args
