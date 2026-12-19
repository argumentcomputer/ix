import IxCC.Recheck.Rc.Produce
import IxCC.Recheck.Codec.RcCertFile
import IxCCTests.Recheck.Rc.Fixtures
import IxCCTests.Rt.Machine
import IxCCTests.Rt.Native
import IxCC.Cfg.Rc.Run

set_option autoImplicit false
namespace IxCCTests.Pipeline.Rc
open IxCC

def check (label : String) (condition : Bool) : IO Unit := do
  unless condition do throw (IO.userError label)

def clock : Nat := 10000
def regionSize : Nat := 16384
def cases : List (Nat × Nat) := [(0, 7), (1, 42), (3, 5)]

/-- Independent complete structural oracle; no evaluated IR supplies it. -/
def listObs (xs : List Nat) : Sem.Obs :=
  xs.foldr (fun n tail => .ctor 1 [.nat n, tail]) (.ctor 0 [])

def expected (name : String) (n seed : Nat) : Sem.Obs :=
  if name == "sharedReverse" then
    .ctor 0 [listObs ((List.range n).map fun i => seed + (n - 1 - i)),
      listObs ((List.range n).map (seed + ·))]
  else if name == "reverseRepeated" then listObs (List.replicate n seed)
  else listObs ((List.range n).map (seed + ·))

structure Compiled where
  name : String
  cert : Recheck.RcReplay.Cert
  artifact : Recheck.RcReplay.Artifact
  machine : IxCCTests.Rt.Machine.Compiled
  anf : List (String × Anf.Program)

def compile (name : String) : IO Compiled := do
  let input ← IxCCTests.Recheck.Rc.Fixtures.source name
  let cfg : Recheck.Config := { names := [name] }
  let (written, produced) ← IO.ofExcept ((Recheck.RcReplay.produce cfg input).mapError (·.message))
  let cert ← IO.ofExcept (Recheck.RcReplay.Cert.ofBytes written.toBytes)
  let artifact ← IO.ofExcept ((Recheck.RcReplay.runUnified cfg input.program cert).mapError (·.message))
  check (name ++ ": serialized replay ELF differs") (produced.backend.object == artifact.backend.object)
  let f := artifact.front
  let p1 ← IO.ofExcept (Anf.convert f.lam)
  let (last, anf) ← IO.ofExcept (cert.base.mid.steps.foldlM
    (init := (p1, [("P1", p1)])) fun (P, stages) step => do
      let next ← step.run cert.base.mid.shrink P
      pure (next, stages ++ [(step.name, next)]))
  check (name ++ ": certificate Anf replay endpoint differs") (last.beq f.anf)
  let root := (f.src.roots.head?.map (·.1)).getD default
  let cfg := { cfg with provenance := some (cfg.provenance.getD (.ixir1Policy root 3 1)) }
  let rcEnv := f.envUnified (Recheck.replayEnv cfg cert.base)
  let laid : Except Recheck.Err (Xv.VProgram × Xv.LProgram × List (String × X86.BlockId)) := do
    let xv ← (Xv.Select.select f.lowered.program).mapError Recheck.Err.ofSelect
    (Xv.Validate.program rcEnv xv cert.base.alloc).mapError Recheck.Err.ofValidate
    let xl ← (Xv.Alloc.applyProgram xv cert.base.alloc).mapError fun message =>
      { stage := .alloc, code := "alloc.apply", message }
    let backendCfg :=
      { Recheck.backendConfig cfg f.lowered root cert.base with reps := f.reps, env := rcEnv }
    let (_, _, exports) ← (Backend.lay xl backendCfg).mapError Recheck.Err.ofBackend
    return (xv, xl, exports)
  let (xv, xl, exports) ← IO.ofExcept (laid.mapError (·.message))
  check (name ++ ": backend replay exports differ") (exports == artifact.backend.exports)
  return {
    name, cert, artifact, anf
    machine := { lir := f.lowered, xv, xl, artifact := artifact.backend } }

def save (logs : System.FilePath) (c : Compiled) : IO Unit := do
  IO.FS.createDirAll logs
  IO.FS.writeBinFile (logs / s!"{c.name}.rc") c.cert.toBytes
  IO.FS.writeBinFile (logs / s!"{c.name}.o") c.artifact.backend.object

def observation {α : Type} (label : String) (read : α → Option Sem.Obs)
    (result : Sem.Result α) : IO Sem.Obs := do
  match result with
  | .ok value =>
    let some obs := read value | throw (IO.userError (label ++ ": complete readback failed"))
    return obs
  | .timeout => throw (IO.userError (label ++ ": timeout"))
  | .stuck => throw (IO.userError (label ++ ": stuck"))
  | .trap => throw (IO.userError (label ++ ": trap"))
  | .resource r => throw (IO.userError s!"{label}: resource {repr r}")

/-- Native rows from the test executable `link` wrote at `exe` (two decoders,
`IxCCTests.Rt.Native.run`), under a 30-second limit, with the inputs, rows
and timing retained. -/
def runNative (logs : System.FilePath) (label : String) (exe : System.FilePath)
    (options : IxCCTests.Rt.Native.Options) (inputs : List (List Nat)) :
    IO (List IxCCTests.Rt.Native.Line) := do
  IO.FS.createDirAll logs
  let inputText := String.join (inputs.map fun xs => String.intercalate " " (xs.map toString) ++ "\n")
  IO.FS.writeFile (logs / (label ++ ".stdin")) inputText
  let start ← IO.monoMsNow
  let rows ← IxCCTests.Rt.Native.run exe options inputs (seconds := some 30)
  IO.FS.writeFile (logs / (label ++ ".stdout")) (String.join (rows.map (·.render ++ "\n")))
  IO.FS.writeFile (logs / (label ++ ".json")) ((Lean.Json.mkObj [
    ("executable", Lean.toJson exe.toString), ("region", Lean.toJson options.region),
    ("stack", Lean.toJson options.stack), ("timeout_seconds", Lean.toJson (30 : Nat)),
    ("elapsed_ms", Lean.toJson ((← IO.monoMsNow) - start))]).pretty ++ "\n")
  check (label ++ ": native output row count") (rows.length == inputs.length)
  return rows

end IxCCTests.Pipeline.Rc
